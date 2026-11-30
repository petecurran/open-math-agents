"""Exclude 48 <= v_3(n) <= 1,000,000 when D has at most one member other than 3."""
from math import gcd, isqrt, prod


def primes_to(bound):
    return [p for p in range(2, bound + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def predecessor(x):
    shifted = x + 1
    return shifted // (shifted & -shifted)


def witness(x, primes):
    if x % 3 == 0:
        return 3
    return next((p for p in primes if x % p == 0 and x % (p*p) != 0), 0)


def exact_obstruction(B, ceiling, primes):
    x = 3**B
    while x > ceiling:
        x = predecessor(x)
        if x > ceiling and witness(x, primes):
            return True
    return False


def finite_window():
    ceiling = 2**93
    precision = 256
    primes = primes_to(101)[2:]
    modulus = 2**precision * 3 * prod(p*p for p in primes)
    residue = 1
    for B in range(1, 1_000_001):
        residue = 3 * residue % modulus
        if B < 60:
            continue
        if B < 230:
            assert exact_obstruction(B, ceiling, primes), B
            continue
        assert 3**230 > 2**precision * ceiling
        x, bits = residue, precision
        proved = False
        while bits:
            shifted = x + 1
            cost = (shifted & -shifted).bit_length() - 1
            if cost >= bits:
                break
            bits -= cost
            x = shifted >> cost
            if witness(x, primes):
                proved = True
                break
        assert proved, B
    print('All exponents 60 through 1000000 have a forced obstruction above 2^93.')


def small_binary_exponents():
    primes = primes_to(1000)[2:]
    for B in range(48, 60):
        # At a <= 74 the other missing d must be divisible by 3,
        # with v_3(d) >= 3: the two multiplicities are each <= 11.
        x = 3**B
        while True:
            x = predecessor(x)
            assert x > 1000
            if x % 3 == 0:
                assert x % 27 != 0
                break
            if witness(x, primes):
                break
    assert 3**4 > 74 and 12*13//2 > 75
    assert 4 + 11 + 2*11 < 48
    print('All 12 cases with a <= 74 excluded.')


def larger_binary_exponents():
    primes = primes_to(1000)[2:]
    # B=48: the required component (3^48+1)/2 has two coprime factors.
    z = 3**16
    factors = ((z+1)//2, z*z-z+1)
    assert min(factors)>1 and gcd(*factors)==1
    assert prod(factors) == predecessor(3**48) > 2**75
    # B=49 is an odd composite, and its first predecessor exceeds this cap.
    assert predecessor(3**49) > 2**73
    for B in range(50,60):
        assert exact_obstruction(B,2**72,primes), B
    print('Cases 48 through 59 at a >= 75 excluded.')


if __name__ == '__main__':
    assert __debug__
    small_binary_exponents()
    larger_binary_exponents()
    finite_window()
