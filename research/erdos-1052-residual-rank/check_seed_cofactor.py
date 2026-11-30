"""Test the cofactor order split, the complete quotient walks and the endpoints."""
from itertools import product
from math import gcd

from missing_factor_paths import predecessor
from ternary_supplier_checks import factor, val


def check_cofactors():
    count = 0
    for a in range(1, 97):
        seed = 2**a+1
        for p,e in factor(seed).items():
            c = seed//p**e
            if c == 1:
                continue
            # Search all exponents and establish this is the first minus one.
            t = next(i for i in range(1,a+1) if pow(2,i,c) == c-1)
            assert pow(2,t,c) == c-1 and gcd(2,c) == 1
            assert all(pow(2,i,c) != 1 for i in range(1,2*t))
            if t == a:
                assert c >= 2*a+1
            else:
                b = a//t
                assert a == t*b and c == 2**t+1 and factor(b) == {b:1}
            count += 1
    print('Checked the cofactor dichotomy for', count, 'exact prime powers.')


def check_two_seed_primes():
    for a in range(1,97):
        fs = factor(2**a+1)
        if len(fs) > 2:
            continue
        if a%2:
            assert a in (1,3,9) or factor(a) == {a:1}
        else:
            b = 2**val(a,2)
            u = a//b
            if u == 1:
                continue
            assert factor(u) == {u:1} and factor(2**b+1) == {2**b+1:1}
            new, = set(fs)-{2**b+1}
            assert new%(2*a) == 1
            if u != 2**b+1:
                assert (2**a+1)//(2**b+1) == new**fs[new]
    assert factor(2**27+1) == {3:4,19:1,87211:1}
    print('Checked the parity and prime-index classification of seeds with at most two primes.')


def check_walks():
    count = 0
    for t, k in product(range(1, 25), range(3, 80, 2)):
        x = 2**t
        first = (x**k+1)//(x+1)
        last = (x**(k-2)+1)//(x+1)
        assert val(first-1, 2) == t
        cur = first
        for i in range(1,t):
            cur = predecessor(cur)
            assert cur == 1+(first-1)//2**i
        assert val(cur+1,2) == t+1 and predecessor(cur) == last
        if k > 10:
            multiples = [j for j in range(k-10,k+1,2) if j%3==0]
            assert len(multiples) == 2
            assert all(((x**j+1)//(x+1)) % (x*x-x+1) == 0 for j in multiples)
        if t%2:
            assert first%3 == k%3
        count += 1
    print('Checked every step of', count, 'quotient walks.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    check_cofactors()
    check_walks()
    check_two_seed_primes()
