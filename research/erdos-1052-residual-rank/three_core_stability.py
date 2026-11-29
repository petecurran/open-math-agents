"""Certificate checks for additional repeated primes at three prescribed cores."""
from collections import Counter
from fractions import Fraction
from math import gcd, prod

from certified_factors import factor
from core_frontier import divisors, fac, odd
from rank_classify import ord2, seeds


CORES = (2187, 264627, 7960923)
LEAST_EXTRA = 2**110
LARGEST_CUTOFF = 576460752303423488000

# Each entry is a divisor of F_k congruent to 2 modulo 3. Primality is unnecessary.
FERMAT_DIVISORS = {
    1: 5, 2: 17, 3: 257, 4: 65537, 5: 641, 6: 67280421310721,
    7: 59649589127497217, 8: 1238926361552897, 9: 2424833, 10: 45592577,
    11: 974849, 12: 114689, 13: 2710954639361, 15: 2327042503868417,
    18: 13631489, 19: 70525124609, 21: 4485296422913, 23: 167772161,
    25: 25991531462657, 26: 76861124116481, 28: 1766730974551267606529,
    29: 2405286912458753, 30: 640126220763137, 36: 2748779069441,
    38: 2917004348489729, 55: 4179340454199820289, 58: 219055085875300925441,
    61: 4057181540151185357230047233, 62: 12857380619375557476353,
    71: 6450752615599935361908737, 73: 188894659314785808547841,
    75: 520961043404985083798310879233, 77: 256896736668108699625062401,
    81: 5241902353849032101525979137, 91: 14072902366596202965053244178433,
}


def compatible_seed(c, a, seed):
    """Necessary valuation constraints when all additional repeated bases are large."""
    capacity = Counter(fac(c))
    components = [p**e for p, e in capacity.items()]
    assert max([2**a+1] + components) < LEAST_EXTRA
    forced = set()
    pending = list(components)
    binary_cost = 0

    def charge(factors):
        for p, e in factors.items():
            assert p < LEAST_EXTRA
            if p in capacity:
                capacity[p] -= e
                if capacity[p] < 0:
                    return False
            elif e == 1 and p not in forced:
                forced.add(p)
                pending.append(p)
            else:
                return False
        return True

    if not charge(seed):
        return False
    while pending:
        x = pending.pop()
        binary_cost += ord2(x+1)
        if binary_cost > a+1:
            return False
        if not charge(Counter(factor(odd(x+1)))):
            return False
    return True


def verify():
    tables = seeds() | seeds(True)
    assert compatible_seed(9, 1, tables[1])
    assert compatible_seed(625, 18, tables[18])
    for c in CORES:
        assert all(not compatible_seed(c, a, tables[a]) for a in range(1, 101))
        sigma = sum(Fraction(1, d) for d in divisors(c))
        correction = 1 / (1 - (1 + 2*sigma) / LEAST_EXTRA)
        binary = 1 + Fraction(1, 2**101)
        path = Fraction(2**103 + 1, 2**103 - 1)
        assert correction > 1 and binary*correction*path < 1 + Fraction(1, 2**100)
    assert LARGEST_CUTOFF+2 < LEAST_EXTRA
    assert set(range(1, 14)) <= FERMAT_DIVISORS.keys()
    for k, d in FERMAT_DIVISORS.items():
        assert 1 < d < LEAST_EXTRA and d % 3 == 2
        assert gcd(d, prod(CORES)) == 1
        assert pow(2, 2**k, d) == d-1
    print('All 300 small-exponent constraints excluded. Two positive controls passed.')
    print('All three interval margins verified, including the cost of a removed path.')
    print('Excluded Fermat indices:', sorted(FERMAT_DIVISORS))


if __name__ == '__main__':
    verify()
