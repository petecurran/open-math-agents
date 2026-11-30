"""Independently check the remaining odd-prime exponents by additive offsets."""
from math import isqrt


def sieve(limit):
    possible = bytearray([1]) * (limit + 1)
    possible[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if possible[p]:
            possible[p*p::p] = bytes((limit-p*p)//p + 1)
    return [p for p in range(2, limit+1) if possible[p]]


def verify(B, primes):
    # After cumulative shift s, the true ancestor is (3^B+c)/2^s.
    # The bit at s in (3^B+c) is set and all lower bits vanish.
    bits = 190
    low = pow(3, B, 2**bits)
    c = s = 0
    residues = [(p, pow(3, B, p*p)) for p in primes]
    while True:
        c += 1 << s
        z = (low + c) % (1 << bits)
        if not z:
            return False
        s = (z & -z).bit_length() - 1
        if B < 200 and 3**B + c <= 2**(93+s):
            return False
        if c % 3 == 0:
            return True
        for p, r in residues:
            if (r+c) % p == 0 and (r+c) % (p*p):
                return True


if __name__ == '__main__':
    assert __debug__ and 3**200 > 2**(190+93)
    primes = sieve(1_000_000)
    test = [p for p in primes if p >= 61]
    small = sieve(127)[2:]
    for p in test:
        assert verify(p, small), p
    print(len(test), 'prime exponents independently excluded by additive offsets.')
