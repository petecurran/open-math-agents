"""Audit the forest inequalities exactly on every marking of all five known examples."""

from fractions import Fraction
from functools import cache
from itertools import combinations
from math import prod


KNOWN = (
    (6, 1, {3: 1}),
    (60, 2, {3: 1, 5: 1}),
    (90, 1, {3: 2, 5: 1}),
    (87360, 6, {3: 1, 5: 1, 7: 1, 13: 1}),
    (146361946186458562560000, 18,
     {3: 1, 5: 4, 7: 1, 11: 1, 13: 1, 19: 1, 37: 1, 79: 1, 109: 1, 157: 1, 313: 1}),
)


def weight(p):
    increment = p + 1
    return (increment & -increment).bit_length() - 1


def ceil_log2(n):
    return (n - 1).bit_length()


@cache
def factors(n):
    primes = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            primes.append(d)
            while n % d == 0:
                n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        primes.append(n)
    return primes


def check_marking(a, c, sigma, simple, parent, marked):
    affected = set()
    for p in marked:
        current = p
        while current is not None:
            affected.add(current)
            current = parent.get(current)
    remaining = simple - affected
    remaining_weight = sum(map(weight, remaining))
    numerator = sigma << remaining_weight
    denominator = c * prod(remaining)
    odd_shifts = prod((p + 1) >> weight(p) for p in remaining)
    assert denominator % odd_shifts == 0
    denominator //= odd_shifts
    partial = Fraction(numerator, denominator)
    assert partial == Fraction(sigma, c) * prod(Fraction(p + 1, p) for p in remaining)
    assert 0 < partial < 2
    gap = Fraction(1, 1 + numerator)
    assert gap <= 1 - partial / 2
    assert gap <= Fraction(1, 2**a + 1) + sum(Fraction(2, p + 1) for p in marked)
    m = min(map(weight, marked))
    assert 2**m <= 2 * (len(marked) + 1) * (1 + numerator)
    return bool(affected - set(marked))


def check_example(n, a, fs):
    assert (1 << a) * prod(p**e for p, e in fs.items()) == n
    assert all(factors(p) == [p] for p in fs)
    assert ((1 << a) + 1) * prod(p**e + 1 for p, e in fs.items()) == 2*n
    c = prod(p**e for p, e in fs.items() if e > 1)
    sigma = prod(p**e + 1 for p, e in fs.items() if e > 1)
    simple = {p for p, e in fs.items() if e == 1}
    parent = {}
    for p in simple:
        choices = [q for q in simple if (q + 1) % p == 0]
        assert len(choices) <= 1
        if choices:
            assert choices[0] > p
            parent[p] = choices[0]
    total = sum(map(weight, simple))
    assert (sigma & -sigma).bit_length() - 1 + total == a + 1
    sorted_weights = sorted(map(weight, simple), reverse=True)
    count = extended = 0
    for k in range(1, len(simple) + 1):
        for marking in combinations(sorted(simple), k):
            extended += check_marking(a, c, sigma, simple, parent, marking)
            count += 1
        tail = sum(sorted_weights[k:])
        L = ceil_log2(4 * (k + 1) * sigma)
        assert total + L <= (1 << k) * (tail + L)
    return count, extended


def seed_paths(limit):
    states = equalities = 0
    for a in range(1, limit + 1):
        seed = (1 << a) + 1
        for root in factors(seed):
            # Distinct paths stay distinct, even when a seed has overlapping trees.
            pending = [(root, 0)]
            while pending:
                p, previous_weight = pending.pop()
                H = previous_weight + weight(p)
                states += 1
                lhs = (1 << min(a, H)) * (p - 1)
                assert lhs <= 1 << (a + 1)
                if p >= 5:
                    assert H < a
                    assert p - 1 <= 1 << (a + 1 - H)
                    if lhs == 1 << (a + 1):
                        equalities += 1
                        assert p == root == seed
                if weight(p) >= 3:
                    assert p != root
                    assert (p - 1) << weight(p) <= 1 << a
                pending.extend((q, H) for q in factors(p + 1) if q > 2)
    return states, equalities


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Enable Python assertions.")
    totals = [check_example(*row) for row in KNOWN]
    states, equalities = seed_paths(36)
    print("Markings checked:", sum(count for count, _ in totals))
    print("Markings with strict extra ancestors:", sum(extra for _, extra in totals))
    print("Prime vertices on binary-seed paths through exponent 36:", states)
    print("Sharp equalities at vertices >= 5:", equalities)
