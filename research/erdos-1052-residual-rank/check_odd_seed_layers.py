"""Exact arithmetic checks for prime-power layers at an odd binary exponent."""
from math import gcd

from five_even_case import certify_prime
from missing_factor_paths import long_obstruction, predecessor
from ternary_supplier_checks import factor, val


def order(p):
    certify_prime(p)
    result = p - 1
    for r in factor(p - 1):
        while result % r == 0 and pow(2, result // r, p) == 1:
            result //= r
    return result


def cone_check():
    count = 0
    for r, top in [(5, 3), (11, 2), (17, 2), (23, 1), (29, 1), (41, 1),
                   (47, 1), (53, 1), (59, 1), (71, 1), (83, 1), (89, 1)]:
        certify_prime(r)
        assert r % 3 == 2
        for j in range(1, top + 1):
            size = r**j
            old = 2**(size // r) + 1
            new = 2**size + 1
            quotient, remainder = divmod(new, old)
            assert not remainder and quotient % 3 == 2 and gcd(quotient, old) == 1
            factors = factor(quotient)
            assert any(q % 3 == 2 and e % 2 for q, e in factors.items())
            for q, e in factors.items():
                assert order(q) == 2*size and val(new, q) == e
                for t in (3, 5, 9):
                    assert val(2**(t*size) + 1, q) == e + val(t, q)
            count += 1
    # At a=55 the first witness 11 loses odd parity, forcing 683.
    assert order(11) == 10 and val(2**55 + 1, 11) == 2
    assert order(683) == 22 and val(2**55 + 1, 683) == 1
    print('Checked', count, 'fully factored layers plus the ascent from 5 to 11 to 683.')


def component_obstruction():
    p = 28059810762433
    assert factor(2**53 + 1) == {3: 1, 107: 1, p: 1}
    assert order(p) == 106 and val(p*p - 1, 2) == 7
    for j, divisor in enumerate((11, 5, 17)):
        x = predecessor(p**(2**j))
        certify_prime(divisor)
        assert x > max(3**13, divisor) and x % divisor == 0 and x % divisor**2 != 0
    # Long traces treat every missing value as smaller than 2^50.
    # The original base is below that ceiling as well.
    assert p < 2**50 and 3**13 < 2**50
    for j in range(3, 101):
        assert long_obstruction(p, 2**j, 50), j
    assert 7 + 101 - 1 > 106 and (2**101)*(p.bit_length()-1) > 106 + 50
    print('Checked all dyadic exponents at the forced factor of 2^53+1, including the tail.')


def sparse_terminal_primes():
    heights = (2, 3, 5, 7, 9, 13)
    possible = {}
    for h in heights:
        options = set()
        for d in (3, 3**h):
            for multiplier in (2, 4):
                p = multiplier*d - 1
                if factor(p) == {p: 1} and order(p) % 4 == 2:
                    options.add(p)
        possible[h] = options
    assert possible == {2: {11}, 3: {11, 107}, 5: {11, 971}, 7: {11, 8747},
                        9: {11}, 13: {11}}
    parents = set()
    for q in set.union(*possible.values()):
        half = order(q)//2
        f = factor(half)
        if len(f) == 1:
            p, e = next(iter(f.items()))
            if p % 3 == 2:
                assert e == 1
                parents.add(p)
    assert parents == {5, 53, 4373}
    assert all(order(p) % 4 == 0 for p in parents)
    for r, q in ((4373, 979553), (97, 1553)):
        certify_prime(q)
        assert q % 3 == 2 and pow(2, r, q) == q-1
        assert pow(2, r, q*q) != q*q-1 and q not in parents
        assert q not in set.union(*possible.values())
    assert order(971) == 194
    print('Checked the terminal list, its pure-order parents and the exclusions at 97 and 4373.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for the replay.')
    cone_check()
    component_obstruction()
    sparse_terminal_primes()
