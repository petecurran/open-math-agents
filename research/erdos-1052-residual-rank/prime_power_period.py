"""Verify the finite bounds for periods twice a prime power with one exception."""

from fractions import Fraction
from math import gcd, isqrt, prod


PERIOD_CUTOFF = 4096
PRIME_CUTOFF = 2 ** 17
TWO_BOUND = Fraction(1712810, 10**6)
THREE_BOUND = Fraction(1650573, 10**6)
OTHER_BOUND = Fraction(32, 21)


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
        assert bound < {2: TWO_BOUND, 3: THREE_BOUND}.get(b, OTHER_BOUND)
        print(b, d, head, f"upper < {limit}", flush=True)
    large_tail = Fraction(1,31) + Fraction(5*32,2*31**2)
    assert large_tail == Fraction(111,961)
    assert Fraction(4,3)/(1-large_tail) < Fraction(8,5)
    assert Fraction(4,3)/(1-large_tail) < OTHER_BOUND
    assert Fraction(8,5)*Fraction(6,5) < Fraction(64,33)
    assert Fraction(12,7)*Fraction(12,11) < Fraction(64,33)
    assert Fraction(12,7)*Fraction(8,7) < Fraction(128,65)
    assert Fraction(119,72)*Fraction(8,7) < Fraction(64,33)
    assert Fraction(119,72)*Fraction(6,5) < Fraction(256,129)
    assert 2**5+1 == 3*11 and 2**6+1 == 5*13
    for q, order in ((5,4), (7,3), (11,10), (13,12)):
        assert pow(2, order, q) == 1 and all(pow(2, j, q) != 1 for j in range(1, order))
    print("All eleven finite heads, the infinite tail constants, and the three seed exclusions passed.")


def two_exceptions():
    def f(x):
        return Fraction(x+1, x)

    at_five, at_six, at_eight = (Fraction(2**(a+1), 2**a+1) for a in (5, 6, 8))
    # The two smallest possible exceptional bases give the largest factors.
    for bound, first, second in [(TWO_BOUND, 7, 11), (THREE_BOUND, 5, 11), (OTHER_BOUND, 5, 7)]:
        assert bound * f(9)/f(3) * f(first)*f(second) < at_five
    assert TWO_BOUND * f(25)/f(5) * f(7)*f(11) < at_five
    assert THREE_BOUND * f(11)*f(13) < at_five
    assert OTHER_BOUND * f(7)*f(11) < at_five
    compulsory_even = (17, 257, 641, 65537)
    for q in compulsory_even:
        assert q % 3 == 2 and pow(2, 4096, q) == 1
    reduced = TWO_BOUND * prod(f(q*q)/f(q) for q in compulsory_even)
    assert reduced * f(7)*f(19) < at_six
    assert reduced * f(7)*f(13) < at_eight
    assert THREE_BOUND * f(5)*f(200) < at_eight
    assert THREE_BOUND * f(5)*f(13)*f(49)/f(7) < at_six
    assert THREE_BOUND * f(5)*f(169)*f(361)/f(19) < at_six
    assert OTHER_BOUND * f(5)*f(13) == at_six
    assert pow(2, 18, 19) == 1 and 2**8+1 == 257
    assert all(257 % r for r in range(2, isqrt(257)+1))
    assert f(3)*f(5)*f(7)*f(13) == at_six and 2**6*3*5*7*13 == 87360
    print("All two-exception bounds and the equality at 87360 passed.")


if __name__ == "__main__":
    check()
    two_exceptions()
