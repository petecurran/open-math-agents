"""Verify the finite bounds for periods twice a prime power with one exception."""

from fractions import Fraction
from math import gcd, isqrt, prod


PERIOD_CUTOFF = 4096
PRIME_CUTOFF = 2 ** 17


def sieve(limit):
    live = bytearray([1]) * limit
    live[:2] = bytes(2)
    for p in range(2, isqrt(limit - 1) + 1):
        if live[p]:
            live[p*p::p] = bytes(len(live[p*p::p]))
    return [p for p in range(2, limit) if live[p]]


def certify_small_factors(number, factors):
    # Remove the reported primes, then test coprimality against every
    # integer below the cutoff using block products. This also detects
    # omitted primes, independently of the sieve and modular-order test.
    rest = number
    assert len(set(factors)) == len(factors)
    for q in factors:
        assert 2 < q < PRIME_CUTOFF and all(q % h for h in range(2, isqrt(q) + 1))
        assert rest % q == 0
        while rest % q == 0:
            rest //= q
    for start in range(2, PRIME_CUTOFF, 256):
        block = prod(range(start, min(start + 256, PRIME_CUTOFF)))
        assert gcd(rest, block) == 1


def check():
    primes = sieve(PRIME_CUTOFF)
    # For k >= 0 the kth layer in the tail has step at least 2^(13+k).
    # Its reciprocal sum is at most (14+k)/2^(13+k).
    tail = Fraction(15, 4096)
    for b in (p for p in primes if p < 32):
        d = 1
        while d*b < PERIOD_CUTOFF:
            d *= b
        assert d < PERIOD_CUTOFF <= d*b
        head = [q for q in primes[1:] if pow(2, 2*d, q) == 1]
        certify_small_factors(2 ** (2*d) - 1, head)
        mass = prod((Fraction(q+1, q) for q in head), start=Fraction(1))
        lost = tail + Fraction(2*d, 17*PRIME_CUTOFF)
        bound = mass / (1-lost)
        limit = {2: Fraction(12, 7), 3: Fraction(119, 72)}.get(b, Fraction(8, 5))
        assert bound < limit
        print(b, d, head, f"upper < {limit}", flush=True)
    large_tail = Fraction(1,31) + Fraction(5*32,2*31**2)
    assert large_tail == Fraction(111,961)
    assert Fraction(4,3)/(1-large_tail) < Fraction(8,5)
    assert Fraction(8,5)*Fraction(6,5) < Fraction(64,33)
    assert Fraction(12,7)*Fraction(12,11) < Fraction(64,33)
    assert Fraction(12,7)*Fraction(8,7) < Fraction(128,65)
    assert Fraction(119,72)*Fraction(8,7) < Fraction(64,33)
    assert Fraction(119,72)*Fraction(6,5) < Fraction(256,129)
    assert 2**5+1 == 3*11 and 2**6+1 == 5*13
    for q, order in ((5,4), (7,3), (11,10), (13,12)):
        assert pow(2, order, q) == 1 and all(pow(2, j, q) != 1 for j in range(1, order))
    print("All eleven finite heads, the infinite tail constants, and the three seed exclusions passed.")


if __name__ == "__main__":
    check()
