"""Finite exact checks for Euler moments and congruence collisions in the simultaneous sieve."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import prod

from seed_prime_orders import order, prime_factors, primes


def euler_moments():
    for count in (6, 12, 18, 24):
        for power in (1, 2, 3, 6):
            direct = Fraction(0)
            coefficients = {}
            for r in range(1, count+1):
                factors = set(prime_factors(2**r-1))
                direct += prod((Fraction(p, p-1)**power for p in factors), start=Fraction(1))
                local = {1: Fraction(1)}
                for p in factors:
                    old = tuple(local.items())
                    local.update((p*d, value*(Fraction(p, p-1)**power-1)) for d, value in old)
                coefficients.update(local)
            expansion = sum((value*(count//(order(d) if d > 1 else 1))
                             for d, value in coefficients.items()), start=Fraction(0))
            assert direct == expansion
    return 16


def residue_checks():
    tests = 0
    for s in (1, 2, 3, 4):
        for slots in combinations(range(1, 8), s):
            differences = [v-u for u, v in combinations(slots, 2)]
            collision = prod(2**r-1 for r in differences)
            for ell in primes(97):
                bad = {0, *(pow(2, -u, ell) for u in slots)}
                assert (len(bad) == s+1) == (collision % ell != 0)
                for residue in range(ell):
                    assert (residue in bad) == (residue == 0 or any(
                        (2**u*residue-1) % ell == 0 for u in slots))
                tests += 1
    for s in (2, 3, 4):
        differences = Counter(slots[-1]-slots[0] for slots in combinations(range(1, 9), s))
        assert max(differences.values()) <= 8**(s-1)
    return tests


def shifted_controls():
    tests = 0
    for h in (1, 3, 5, 9, 15):
        for u in range(1, 8):
            for v in range(1, 8):
                if u == v and h == 1:
                    continue
                collision = abs(2**u-h*2**v)
                for ell in primes(41):
                    residues = {0, pow(2, -u, ell)}
                    if h % ell:
                        residues.add(pow((2**v)*h, -1, ell))
                    assert (len(residues) == 3) == (h*collision % ell != 0)
                    tests += 1
    return tests


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    print('Exact Euler moment expansions', euler_moments(), flush=True)
    print('Residue collision checks', residue_checks(), flush=True)
    print('Two different predecessor collision checks', shifted_controls(), flush=True)
