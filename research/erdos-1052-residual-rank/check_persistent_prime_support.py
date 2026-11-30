"""Exact finite checks for the odd-component gap and the binary-shift obstruction."""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import prod


def check_gaps():
    cases = 0
    for k in range(1, 6):
        bound = Fraction(1, 4 * (4*k)**(2**k-1))
        for values in combinations_with_replacement(range(3, 28, 2), k):
            abundance = Fraction(prod(x+1 for x in values), prod(values))
            if abundance < 2:
                # The rational quantity 1-U/2 is itself a lower bound on log(2/U).
                # These finite examples even satisfy the test with that smaller gap.
                assert 1 - abundance/2 >= bound
                cases += 1
    return cases


def check_transitions():
    observed = set()
    for source in range(7, 400):
        if source % 3 != 1 or source % 5 in (0, 4):
            continue
        for shift in range(1, 65):
            target = (source << shift) - 1
            if target % 3 != 1 or target % 5 in (0, 4):
                continue
            observed.add((source % 5, target % 5, shift % 4))
    assert observed == {(1, 1, 1), (1, 2, 3), (2, 3, 1), (3, 3, 3)}
    return observed


def check_periods():
    tested = 0
    for p in range(3, 500, 2):
        if any(p % d == 0 for d in range(2, 1+int(p**0.5))):
            continue
        for h in range(1, 32):
            x = 0
            multiplier = pow(2, h, p)
            for i in range(1, p+1):
                x = (multiplier*x-1) % p
                if x == 0:
                    break
            assert x == 0
            tested += 1
    return tested


def check_components():
    examples = [
        {2: 1, 3: 1}, {2: 2, 3: 1, 5: 1}, {2: 1, 3: 2, 5: 1},
        {2: 6, 3: 1, 5: 1, 7: 1, 13: 1},
        {2: 18, 3: 1, 5: 4, 7: 1, 11: 1, 13: 1, 19: 1, 37: 1,
         79: 1, 109: 1, 157: 1, 313: 1},
    ]
    for factors in examples:
        n = prod(p**e for p, e in factors.items())
        assert prod(1+p**e for p, e in factors.items()) == 2*n
        simple = {p for p, e in factors.items() if p > 2 and e == 1}
        repeated = {p for p, e in factors.items() if p > 2 and e >= 2}
        seen = set()
        spending = 0
        for p in simple:
            odd = p+1
            while odd % 2 == 0:
                odd //= 2
            for q in repeated:
                if odd % q == 0:
                    spending += 1
                while odd % q == 0:
                    odd //= q
            for q in simple:
                if odd % q == 0:
                    assert q < p and q not in seen
                    seen.add(q)
                    odd //= q
            assert odd == 1
        assert spending <= sum(factors[q] for q in repeated)
    return len(examples)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    print('Strictly deficient odd products:', check_gaps())
    print('Residue transitions:', sorted(check_transitions()))
    print('Constant-shift permutation returns:', check_periods())
    print('Unitary perfect forest identities:', check_components())
