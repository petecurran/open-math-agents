"""Exact finite controls for the supplier sieve, prefix margins and predecessor estimates."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import gcd, prod

from known_odd_splits import KNOWN
from seed_prime_orders import order, prime_factors
from three_free_shared_leaves import unknown_loss


def harmonic(items):
    return sum((F(1, j) for j in items), start=F(0))


def sieve_controls():
    tests = 0
    for max_i in (7, 16, 31, 64):
        for max_j in (3, 11, 32, 63):
            for h in (1, 3, 15, 35, 105, 1001):
                odds = list(range(1, max_i + 1, 2))
                all_j = list(range(1, max_j + 1, 2))
                allowed = [j for j in all_j if gcd(j, h) == 1]
                correction = prod(F(p - 1, p) for p in set(prime_factors(h)))
                assert harmonic(allowed) >= correction * harmonic(all_j)
                pairs = Counter()
                for i in odds:
                    for j in allowed:
                        d = i*j
                        factors = prime_factors(d)
                        if len(set(factors)) == len(factors):
                            pairs[d] += 1
                surviving = sum((F(count, d) for d, count in pairs.items()), start=F(0))
                assert 4*surviving >= harmonic(odds)*harmonic(allowed)
                for d, count in pairs.items():
                    eligible = sum(p <= max_j and h % p != 0 for p in prime_factors(d))
                    assert count <= 2**eligible
                tests += 1
    return tests


def prefix_controls():
    tests = 0
    for size in range(6):
        for prefix in combinations((5, 7, 11, 13, 17, 19), size):
            for slots in range(9 - size):
                for rest in (F(1, 60), F(1, 100), F(1, 200)):
                    prime = max((23, *prefix))
                    margin = unknown_loss(prefix, prime, slots, rest) - unknown_loss(prefix, prime, slots, 0)
                    assert margin >= 2*rest/(1-rest)
                    tests += 1
    return tests


def seed_controls():
    tests = 0
    for a in range(1, 30):
        seed_primes = set(prime_factors(2**a+1))
        by_order = defaultdict(list)
        for q in sorted(seed_primes):
            m = order(q)
            assert 2*a % m == 0 and a % m != 0
            by_order[m].append(q)
        for m, primes in by_order.items():
            assert len(primes) <= m
            assert all(q >= i*m+1 for i, q in enumerate(primes, 1))
            assert harmonic(primes) <= harmonic(range(1, m+1))/m
        for start in (1, 3, 141):
            values = [start+2*i for i in range(a+1)]
            for cutoff in (2, 5, 10, a):
                deleted = [d for d in values if any(d % q == 0 for m, qs in by_order.items()
                                                       if m > cutoff for q in qs)]
                exact_cap = sum((harmonic(range(1,m+1))/m for m in by_order if m>cutoff), start=F(0))
                assert harmonic(deleted) <= harmonic(range(1, a+2))*exact_cap
                tests += 1
    return tests


def example_controls():
    for n in KNOWN:
        exponents = Counter(prime_factors(n))
        powers = {p: p**e for p, e in exponents.items()}
        suppliers = defaultdict(set)
        simple = Counter()
        odd_donors = {}
        for p, x in powers.items():
            for q in set(prime_factors(x+1)) - {2}:
                suppliers[q].add(p)
                simple[q] += p != 2 and exponents[p] == 1
            if p != 2:
                u = ((x+1) & -(x+1)).bit_length()-1
                d = (x+1) >> u
                odd_donors[p] = (u, d)
                if exponents[p] >= 2:
                    assert 2*d >= p*p
        assert sum(u for u, _ in odd_donors.values()) == exponents[2]+1
        for q, donors in suppliers.items():
            assert simple[q] <= len(donors) <= exponents[q]
        missing = {d for _, d in odd_donors.values() if d > 1 and d not in powers.values()}
        for d in missing:
            unique = {q for q in prime_factors(d) if len(suppliers[q]) == 1}
            for q in unique:
                assert d % powers[q] == 0 and sum(k % q == 0 for k in missing) == 1
            if len(unique) == 1:
                q = next(iter(unique))
                if exponents[q] == 1:
                    h = d//q
                    assert h > 1 and all(len(suppliers[r]) >= 2 for r in prime_factors(h))
    return len(KNOWN)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    print('Weighted squarefree pair and sieve checks', sieve_controls(), flush=True)
    print('Rational margin checks', prefix_controls(), flush=True)
    print('Seed-order and multiples checks', seed_controls(), flush=True)
    print('Exact full-component controls', example_controls(), flush=True)
