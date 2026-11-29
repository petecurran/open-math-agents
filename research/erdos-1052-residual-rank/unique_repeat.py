"""Replay the single-repeated-odd-prime bounds, including the large Fermat sieve."""
from collections import Counter
from contextlib import redirect_stdout
from fractions import Fraction as F
from io import StringIO
from math import prod
from pathlib import Path
import subprocess
import tempfile

from certified_factors import factor
from quant_replay import odd
from rank_classify import seeds
from variable_core import configurations, omitted, parent_bound, prime, profiles, run

LIMITS = [23, 63, 127, 511] + [2000 * 4 ** i for i in range(32)]
STEPS = [23, 63, 127, 511]
TAIL = F(10 ** 35, 10 ** 35 - 4)
LARGE = {4: [65537], 9: [2424833], 10: [45592577], 11: [974849],
         12: [114689, 26017793, 63766529], 18: [13631489],
         19: [70525124609], 23: [167772161]}


def check_forest_generator():
    for p, capacity in [(17, 11), (19, 1), (257, 5), (65537, 5)]:
        direct = {}
        for x in range(7, 2001, 6):
            if x == p or not prime(x):
                continue
            factors = Counter(factor(odd(x + 1)))
            factors.pop(p, None)
            cost = capacity ** factors.pop(capacity, 0) if capacity > 1 else 1
            if any(e != 1 or child not in direct for child, e in factors.items()):
                continue
            nodes = {x}
            leaves = set() if factors else {x}
            for child in factors:
                subtree, terminals, subcost, _ = direct[child]
                if nodes & subtree:
                    break
                nodes.update(subtree)
                leaves.update(terminals)
                cost *= subcost
            else:
                if capacity % cost == 0:
                    value = prod(F(t + 1, t) for t in nodes)
                    direct[x] = frozenset(nodes), frozenset(leaves), cost, value
        assert direct == profiles(capacity, 2000, 0, {}, p)


def check_fermat_sieve():
    source = Path(__file__).with_name('fermat_candidates.cpp')
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / 'sieve'
        subprocess.run(['c++', '-std=c++17', '-O3', str(source), '-o', str(binary)], check=True)
        output = subprocess.check_output([str(binary)], text=True)
    expected = [(k, p) for k, ps in LARGE.items() for p in ps if k >= 6]
    assert [tuple(map(int, line.split())) for line in output.splitlines()] == expected
    for k, ps in LARGE.items():
        for p in ps:
            assert prime(p) and p % 3 == 2 and pow(2, 2 ** k, p) == p - 1
    assert all(prime(p) for p in (5, 17, 257, 641, 6700417))
    assert 2 ** 32 + 1 == 641 * 6700417
    assert 6700417 % 3 == 1


def forest(s, limits, p, a, e, paid=False):
    # Keep routine output compact. Failures retain the identifying arguments.
    log = StringIO()
    with redirect_stdout(log):
        roots = run(s, limits, repeat=p, amin=a, emin=e, supplier_paid=paid, extra_factor=TAIL)
    return roots


def empty(s, limits, p, a, e, paid=False):
    roots = forest(s, limits, p, a, e, paid)
    assert not roots, (s, p, a, e, roots[:2])


def ledger(roots, cutoff, p, s, paid=False):
    tree = profiles(1 if paid else s, cutoff, 0, {}, p)
    return [{3, s}.union(*(tree[r][0] for r in row)) for row in roots]


def check_large():
    check_fermat_sieve()
    assert prime(8681) and (65537 ** 2 + 1) % 8681 == 0 and 8681 % 3 == 2
    assert (65537 ** 4 + 1) % 17 == 0 and (17 + 1) % 9 == 0
    for k, ps in LARGE.items():
        if len(ps) > 1:
            continue
        p, = ps
        for s in (5, 11):
            empty(s, LIMITS, p, 80, 8 if p == 65537 else 2)
        print('large unique base excluded for a >= 80', p)
    # With a < 80 and a >= 10 only the k=4 candidate survives the seed test.
    assert [a for a in range(10, 80) if a % 32 == 16] == [16, 48]
    assert pow(2, 48, 193) == 192 and prime(193) and prime(97) and 194 == 2 * 97
    assert 98 % 49 == 0
    small = STEPS + [2000]
    empty(11, small, 65537, 16, 8)
    rows = ledger(forest(5, small, 65537, 16, 8), 2000, 65537, 5)
    assert rows and min(1 + sum(((x + 1) & -(x + 1)).bit_length() - 1 for x in row)
                        for row in rows) == 24


def supplier_ceiling(p, start=97, a=40):
    # If s >= start then the extra label s is larger than the whole small cover.
    cutoff = 63
    assert start > cutoff + 1
    tree = profiles(1, cutoff, 0, {}, p)
    correction = (1 + F(1, start)) / (1 - F(2 * p, start * (p - 1)))
    fixed = F(4, 3) * (1 + F(1, 2 ** a)) * (1 + F(1, p ** 2))
    for roots, _, value in configurations(tree, (), 0, 1, set(), cutoff):
        paths = [parent_bound(r, roots, tree, 1, cutoff, p) for r in roots]
        high = value * fixed / (1 - omitted(1, cutoff, p))
        assert high * correction * TAIL * prod(F(x + 1, x - 1) for x in paths) < 2


def check_medium():
    exceptions = {19, 23, 41, 53, 83, 97}
    for p in range(19, 1000, 2):
        if not prime(p):
            continue
        supplier_ceiling(p)
        for s in [0, 1] + [x for x in range(5, 97, 6) if prime(x) and x not in (5, 11, p)]:
            empty(s, STEPS, p, 40, 2)
        if p not in exceptions:
            empty(5, STEPS + [2000, 8000, 32000, 128000], p, 40, 2, paid=True)
    # A supplier outside the seed forces a unique 2 mod 3 divisor of F_k.
    candidates = {(k, p) for p in range(19, 1000, 2) if prime(p) and p % 3 == 2
                  for k in range(1, 10) if pow(2, 2 ** k, p) == p - 1}
    assert candidates == {(3, 257), (5, 641)}
    # If 641 is repeated, the other F_5 factor forces two different suppliers of 3.
    assert all(prime(p) for p in (6700417, 3350209, 335021))
    assert 6700418 == 2 * 3350209 and 3350210 == 2 * 5 * 335021 and 335021 % 3 == 2
    for p in (83, 97):
        assert (p ** 2 + 1) % 5 == 0
        if p == 83:
            assert (p + 1) % 3 == 0 and (p ** 4 + 1) % 17 == 0
        else:
            assert (p + 1) % 49 == 0 and prime(233) and (p ** 4 + 1) % 233 == 0 and 233 % 3 == 2
        empty(5, LIMITS, p, 100, 8, paid=True)


def small_seed_excludes(a, p, binary_factors):
    # Factor the known increments, stopping whenever the repeated base is reached.
    sources = set()
    p_used = 0
    todo = [binary_factors]
    while todo:
        for q, e in todo.pop().items():
            if q == p:
                p_used += e
            elif q in sources or e > 1:
                return True
            else:
                sources.add(q)
                todo.append(Counter(factor(odd(q + 1))))
    if not p_used:
        return True
    slots = a - sum(((q + 1) & -(q + 1)).bit_length() - 1 for q in sources)
    if slots < 0:
        return True
    lower = F(2 ** a + 1, 2 ** a) * prod(F(q + 1, q) for q in sources)
    if lower >= 2:
        return True
    candidates = [q for q in range(3, 2000, 2) if q != p and q not in sources and prime(q)
                  and (3 not in sources or q % 3 != 2)][:slots]
    assert len(candidates) == slots
    upper = lower * (1 + F(1, p ** max(2, p_used))) * prod(F(q + 1, q) for q in candidates)
    return upper < 2


def check_small_exponents():
    tables = seeds() | seeds(True)
    exceptions = {19, 23, 41, 53, 257}
    for a in range(1, 100):
        for p in range(19, 1000, 2):
            if p not in exceptions and prime(p):
                assert small_seed_excludes(a, p, tables[a]), (a, p)
    # Positive controls: this bound must retain the two known repeated-base examples.
    assert not small_seed_excludes(1, 3, tables[1])
    assert not small_seed_excludes(18, 5, tables[18])


def check_extra_fermat_supplier():
    # No supplier 11 when the fixed base is outside the nine and the other
    # repeated primes together have reciprocal mass at most 10^-35.
    for p in range(19, 1000, 2):
        if prime(p) and p not in {19, 23, 41, 53, 257}:
            empty(11, STEPS, p, 40, 2)
    least = 1000
    cutoff = [23, 63, 127, 251]
    correction = (1 + F(1, least ** 2)) / (1 - F(24, 11 * (least - 1)))
    with redirect_stdout(StringIO()):
        assert not run(11, cutoff, repeat=None, amin=10, extra_factor=TAIL * correction)
    assert F(1, 10**11 + 1) + F(1, 10**35) < F(1, 10**11)
    assert F(1, 1009) + F(1, 10**35) < F(1, 1000)


def check_seven_thirteen():
    # With no extra exceptional Fermat divisor, a 2 mod 3 ordinary supplier
    # must be paid by the binary seed, because both bases are 1 mod 3.
    for p in (7, 13):
        supplier_ceiling(p)
        for s in [0, 1, 11] + [x for x in range(17, 97, 6) if prime(x)]:
            empty(s, STEPS + [2000], p, 40, 2)
        empty(5, STEPS + [2000], p, 10, 2, paid=True)
        # For 10 <= a < 40 the paid ordinary supplier is either 5 or at
        # least 11. In the latter case retain its abundance and discard its
        # other forced children; all remaining simple vertices have label budget 1.
        tree = profiles(1, 63, 0, {}, p)
        for roots, _, value in configurations(tree, (), 0, 1, set(), 63):
            paths = [parent_bound(r, roots, tree, 1, 63, p) for r in roots]
            total = F(4, 3) * F(12, 11) * (1 + F(1, 2**10)) * (1 + F(1, p**2))
            total *= TAIL * value / (1 - omitted(1, 63, p))
            assert total * prod(F(y + 1, y - 1) for y in paths) < 2
        empty(0, STEPS, p, 10, 2)
        empty(1, STEPS, p, 10, 2)
    d = seeds() | seeds(True)
    assert all(small_seed_excludes(a, 7, d[a]) for a in range(1, 10))
    assert all(small_seed_excludes(a, 13, d[a]) for a in range(1, 10) if a != 6)
    assert F(13, 8) * F(170, 169) * F(20, 19)**3 < 2
    assert F(13, 8) * F(170, 169) * F(8, 7) < 2


def check_remaining_suppliers():
    tables = seeds() | seeds(True)
    for p in (11, 17, 19, 23, 41, 53, 257):
        left = [a for a in range(1, 100) if not small_seed_excludes(a, p, tables[a])]
        assert left == {17: [4], 257: [8]}.get(p, [])
    # At 17, a=4 there is a supplier 5 or 11 and at most one further ordinary prime.
    assert F(17, 16) * F(290, 289) * F(8, 5) * F(8, 7) < 2
    # At 257, a=8 the known binary and repeated components rule out every supplier.
    supplier_ceiling(257, a=8)
    options = [0, 1] + [s for s in range(5, 97, 6) if prime(s)]
    for s in options:
        if s != 5:
            empty(s, STEPS, 257, 8, 2)
    rows = ledger(forest(5, STEPS, 257, 8, 2), 511, 257, 5)
    assert rows and min(1 + sum(((q + 1) & -(q + 1)).bit_length() - 1 for q in row)
                        for row in rows) == 11
    supplier_ceiling(11)
    for s in [0, 1] + [v for v in range(17, 97, 6) if prime(v)]:
        empty(s, STEPS + [2000], 11, 40, 2)
    empty(11, STEPS + [2000], 257, 40, 2)
    assert pow(2, 5, 11) == 10 and pow(2, 4, 17) == 16 and pow(2, 8, 257) == 256
    assert 19 % 5 == 4


def check_seventeen():
    supplier_ceiling(17, start=71, a=6)
    for s in (0, 1, 23, 29, 41, 47, 53, 59):
        empty(s, [23, 63, 127], 17, 6, 2)
    assert F(17,16) * F(290,289) * F(8,7) ** 4 < 2
    assert F(17,16) * F(290,289) * F(4,3) * F(24,23) * F(8,7) < 2
    # At a>=12, e>=4 all of these ordinary vertices occur if 11 is present.
    small = STEPS + [2000]
    rows = ledger(forest(11, small, 17, 12, 4), 2000, 17, 11)
    assert len(rows) == 36
    assert set.intersection(*rows) == {3, 7, 11, 13, 31, 43, 61, 67, 103}


if __name__ == '__main__':
    check_forest_generator()
    check_large()
    check_medium()
    check_small_exponents()
    check_extra_fermat_supplier()
    check_seven_thirteen()
    check_seventeen()
    check_remaining_suppliers()
    print('Verified the unique-base bound, the nine-base list for all a, and the 17-and-11 implications.')
