"""Exact bounds for the four-simple, four-exact-square branch of Erdős 1052."""
from fractions import Fraction
from math import gcd, isqrt, prod

CUTOFF = 1000
SCALE = 10**12
SIMPLE = (3, 5, 7, 13)
SIMPLE_ABUNDANCE = Fraction(128, 65)


def primes_through(limit):
    return [p for p in range(3, limit+1, 2)
            if all(p % d for d in range(3, isqrt(p)+1, 2))]


def upper(squares, exponent, restricted=False):
    base = SIMPLE_ABUNDANCE * prod(Fraction(q*q+1, q*q) for q in squares)
    # An actual upper bound may include primes absent from the solution.
    # If the given list merely majorizes the square upgrades, evaluate
    # the fictitious product for that list against the unconstrained cube baseline.
    total = 0
    for p in primes_through(CUTOFF):
        if p in SIMPLE or p in squares:
            continue
        power = p**3
        if restricted:
            # Primes at bases indexed here, when present, have exponent >= 3.
            # A rejected cube can be bounded already by the fourth power.
            if gcd(power+1, prod(SIMPLE)) > 1 or base*(1+Fraction(1, power)) >= 2:
                power *= p
        total += (SCALE + power - 1)//power
    total += (SCALE + 2*CUTOFF**2 - 1)//(2*CUTOFF**2)
    assert total < SCALE
    return base * Fraction(2**exponent+1, 2**exponent) * Fraction(SCALE, SCALE-total)


def run():
    for label, squares, a, restricted in (
        ('without 11', (17,19,23,29), 12, False),
        ('without 17', (11,19,23,29), 12, False),
        ('without 19 once 17 is forced', (11,17,29,31), 12, False),
        ('fourth square at 37 or above, or absent', (11,17,19,37), 16, False),
        ('last square at 31', (11,17,19,31), 20, True),
    ):
        high = upper(squares, a, restricted)
        print(label, 'ceiling in millionths', -(-high.numerator*10**6//high.denominator))
        assert high < 2
    base29 = SIMPLE_ABUNDANCE*prod(Fraction(p*p+1,p*p) for p in (11,17,19,29))
    assert base29 > 2
    base31 = SIMPLE_ABUNDANCE*prod(Fraction(p*p+1,p*p) for p in (11,17,19,31))
    assert base31*(1+Fraction(1, 2**16)) > 2
    assert base31 < 2
    assert (2**12+1) == 17*241
    assert (11**2+1, 17**2+1, 19**2+1, 31**2+1) == (2*61,2*5*29,2*181,2*13*37)
    assert set(SIMPLE).isdisjoint({29,61,181,241})
    print('Overshoots and forced factors checked.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    run()
