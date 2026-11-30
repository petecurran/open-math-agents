"""Finite arithmetic checks for the uniform exponent obstruction."""
from math import gcd, prod


def factor(value):
    factors = {}
    divisor = 2
    while divisor * divisor <= value:
        while value % divisor == 0:
            value //= divisor
            factors[divisor] = factors.get(divisor, 0) + 1
        divisor = divisor + 1 if divisor == 2 else divisor + 2
    if value > 1:
        factors[value] = factors.get(value, 0) + 1
    return factors


def valuation_two(number):
    return (number & -number).bit_length() - 1


def odd_part(number):
    return number >> valuation_two(number)


def check(p, exponent):
    q = p**exponent
    order = next(t for t in range(1, p) if pow(2, t, p) == 1)
    h = valuation_two(p*p-1)
    witnesses = []
    for ell in factor(exponent):
        if ell == 2:
            continue
        x = p**(exponent // ell)
        a = odd_part(x + 1)
        quotient, remainder = divmod(q + 1, x + 1)
        assert remainder == 0 and quotient % 2 and quotient > ell
        assert (a == 1) == (exponent == ell and odd_part(p+1) == 1)
        if a > 1:
            assert gcd(a, quotient) in (1, ell)
            if gcd(a, quotient) == ell:
                assert quotient % (ell*ell) != 0
            missing = odd_part(q+1)
            assert missing == a * quotient and (missing << order) > q
            if missing < 10**7:
                assert len(factor(missing)) >= 2
            witnesses.append(missing)
    if exponent >= 2 and exponent & (exponent-1) == 0:
        s = h + valuation_two(exponent) - 1
        assert valuation_two(q-1) == s
        if s > order:
            x = q
            for i in range(1, order+1):
                x = odd_part(x+1)
                assert x == 1 + ((q-1) >> i)
            assert 1 < x < q and x % p == 0 and (x << order) > q
            witnesses.append(x)
    return witnesses


def verify():
    primes = [p for p in range(3, 200, 2) if factor(p) == {p: 1}]
    for p in primes:
        for exponent in range(1, 257):
            check(p, exponent)
    for n in (6, 60, 90, 87360, 146361946186458562560000):
        factors = factor(n)
        assert prod(p**e+1 for p, e in factors.items()) == 2*n
        components = {p**e for p, e in factors.items() if p != 2}
        missing = {odd_part(q+1) for q in components} - components - {1}
        for p, e in factors.items():
            if p != 2:
                assert all(x <= max(missing | {1}) for x in check(p, e))
    print(f"Checked {len(primes)*256} prime/exponent pairs and five unitary perfect numbers.")


if __name__ == "__main__":
    assert __debug__
    verify()
