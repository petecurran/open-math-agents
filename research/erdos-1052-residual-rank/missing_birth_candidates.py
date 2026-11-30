"""Enumerate all candidate missing values from the necessary small birth in the k=24 cases."""
from fractions import Fraction
from math import gcd, isqrt


def prime_power_table(limit):
    flags = bytearray([1])*(limit+1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(limit)+1):
        if flags[p]:
            flags[p*p::p] = bytes((limit-p*p)//p+1)
    # Finish the Eratosthenes scan before marking nonprime powers.
    primes = [p for p in range(2, isqrt(limit)+1) if flags[p]]
    for p in primes:
        q = p*p
        while q <= limit:
            flags[q] = 1
            q *= p
    return flags


def candidate_registers(prefix, flags):
    terminal = prefix[-1]
    fixed = set(prefix)
    nonterminal = 1
    for p in prefix[:-1]:
        nonterminal *= p
    values = set()
    count = 0
    for q in range(7, len(flags), 6):
        if not flags[q] or q in fixed:
            continue
        shifted = q+1
        d = shifted // (shifted & -shifted)
        if d >= 5 and d != terminal and gcd(d, nonterminal) == 1:
            count += 1
            values.add(d)
    return count, values


def birth_limit(k):
    c = 2**k+4
    assert Fraction(1, c)-Fraction(1, 2**207) > Fraction(1, c+1)
    return 4*(c+1)//3


def verify():
    limit = birth_limit(24)
    assert limit == 22369628
    flags = prime_power_table(limit)
    for prefix, expected in [((3, 11, 43), (635361, 595458)),
                             ((3, 5, 79, 157), (522660, 492155))]:
        count, values = candidate_registers(prefix, flags)
        assert (count, len(values)) == expected and max(values) == 11184799
        print(prefix, count, 'candidate births;', len(values), 'distinct possible d')


if __name__ == '__main__':
    assert __debug__
    verify()
