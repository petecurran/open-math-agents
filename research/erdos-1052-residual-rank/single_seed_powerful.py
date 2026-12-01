"""Exhaust composite odd parts of the binary exponent with at most one simple seed prime."""

import argparse
from array import array
from collections import Counter, deque
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
import json

from check_ternary_closure import certify_primes
from fixed_binary_ordered import full_factors

LIMIT = 10**12


def sieve(limit):
    least = array("I", range(limit+1))
    for p in range(2, isqrt(limit)+1):
        if least[p] == p:
            for j in range(p*p, limit+1, p):
                if least[j] == j:
                    least[j] = p
    return least


SMALL = sieve(1000000)
PRIMES = [p for p in range(2, len(SMALL)) if SMALL[p] == p]


@cache
def factor(n):
    assert n > 0
    if n > (len(SMALL)-1)**2:
        return full_factors(n)
    fs = []
    value = n
    for p in PRIMES:
        if value < len(SMALL) or p*p > value:
            break
        e = 0
        while value % p == 0:
            value //= p
            e += 1
        if e:
            fs.append((p, e))
    while 1 < value < len(SMALL):
        p, e = SMALL[value], 0
        while value % p == 0:
            value //= p
            e += 1
        fs.append((p, e))
    if value > 1:
        fs.append((value, 1))
    assert prod(p**e for p,e in fs) == n
    return tuple(fs)


def seed_cases(limit, path, gp):
    rows = {int(k): row for k,row in json.loads(path.read_text()).items()}
    needed = set()
    cases = []
    for a in range(1, ((limit-1).bit_length()-1)**2+1):
        odd = a // (a & -a)
        divisors = factor(odd)
        if sum(e for _, e in divisors) < 2:
            continue
        s = a // divisors[0][0]
        T = (1 << s) + 1
        if T > limit:
            continue
        S = (1 << a) + 1
        if S > limit*T and prod(p**max(2,e) for p,e in factor(T)) > limit:
            continue
        needed.add(a)
        assert prod(rows[a]) == S
        counts = Counter(rows[a])
        for q in [1, *sorted(counts)]:
            if q != 1 and counts[q] != 1:
                continue
            required = tuple((p, max(e,2)) for p,e in sorted(counts.items()) if p != q)
            if prod(p**e for p,e in required) <= limit:
                cases.append((a, q, required))
    assert needed == set(rows)
    certify_primes({p for row in rows.values() for p in row}, gp)
    return rows, cases


def fixed_powers(required, limit):
    def extend(index, value, powers):
        if index == len(required):
            yield value, powers
            return
        p, e = required[index]
        value *= p**e
        while value <= limit:
            yield from extend(index+1, value, powers + ((p,e),))
            value *= p
            e += 1
    yield from extend(0, 1, ())


def cores(required, q, limit):
    excluded = q*prod(p for p,_ in required)
    for base, powers in fixed_powers(required, limit):
        room = limit//base
        y = 1
        while y**3 <= room:
            if gcd(y,excluded) == 1 and all(e == 1 for _,e in factor(y)):
                for x in range(1, isqrt(room//y**3)+1, 2):
                    if gcd(x,excluded) != 1:
                        continue
                    free = Counter({p:2*e for p,e in factor(x)})
                    free.update({p:3 for p,_ in factor(y)})
                    yield powers + tuple(free.items())
            y += 2


def check_small_cores(cases):
    cutoff = 50001
    direct = [c for c in range(1, cutoff+1, 2) if all(e >= 2 for _,e in factor(c))]
    for a, q, required in cases:
        base = prod(p**e for p,e in required)
        expected = {c for c in direct if c % base == 0 and gcd(c,q) == 1}
        values = [prod(p**e for p,e in powers) for powers in cores(required,q,cutoff)]
        assert len(values) == len(expected) and set(values) == expected
    print("Powerful-core generator checked by direct factorization through", cutoff, flush=True)


def completion(a, seed, powers):
    fixed = dict(powers)
    demand = Counter()
    queue = deque()
    weight = 0

    def allocate(fs):
        nonlocal weight
        for p,e in fs:
            if p == 2:
                weight += e
                if weight > a+1:
                    return False
            else:
                demand[p] += e
                if demand[p] > fixed.get(p, 1):
                    return False
                if p not in fixed:
                    queue.append(p)
        return True

    if not allocate(seed):
        return None
    for p,e in powers:
        if not allocate(factor(p**e+1)):
            return None
    while queue:
        p = queue.popleft()
        if not allocate(factor(p+1)):
            return None
    if weight != a+1 or any(demand[p] != e for p,e in powers):
        return None
    fs = {**dict(demand), **fixed}
    n = (1 << a)*prod(p**e for p,e in fs.items())
    assert ((1 << a)+1)*prod(p**e+1 for p,e in fs.items()) == 2*n
    return n


def run(path, gp):
    rows, cases = seed_cases(LIMIT, path, gp)
    print(len(rows), "seed factorizations proved;", len(cases), "possible choices of the simple prime",
          flush=True)
    print("Possible binary exponents:", sorted({a for a,_,_ in cases}), flush=True)
    check_small_cores(cases)
    controls = [(1, [3], (), 6), (1, [3], ((3,2),), 90), (2, [5], (), 60),
                (6, [5,13], (), 87360),
                (18, [5,13,37,109], ((5,4),), 146361946186458562560000)]
    for a, row, powers, n in controls:
        assert completion(a, tuple(Counter(row).items()), powers) == n
    counts = Counter()
    successes = set()
    for a,q,required in cases:
        seed = tuple(Counter(rows[a]).items())
        for powers in cores(required, q, LIMIT):
            counts[a] += 1
            n = completion(a, seed, powers)
            if n is not None:
                successes.add(n)
        print("Checked", a, q, "cumulative cores at this exponent", counts[a], flush=True)
    print("Core/exponent pairs:", sum(counts.values()), "solutions:", sorted(successes), flush=True)
    assert sum(counts.values()) == 270945 and not successes


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--gp", default="gp")
    parser.add_argument("--factors", type=Path, default=Path("single-seed-factors.json"))
    args = parser.parse_args()
    if not __debug__:
        raise ValueError("Enable assertions.")
    run(args.factors, args.gp)
