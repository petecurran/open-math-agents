"""Independently reconstruct prime additions between two nearby binary exponents."""

from fractions import Fraction
from math import gcd, prod

from core_exponent_pairs import compatible, fits_support, signature
from fixed_binary_ordered import full_factors


def is_prime(value):
    return value > 1 and full_factors(value) == ((value, 1),)


def additions(a, b):
    assert 1 <= a < b <= 2*a
    x, y = 2**a, 2**b
    g = gcd(x+1, y+1)
    root = (y+1)//g
    remaining = (x+1)//g
    current = root
    components = []
    weights = []
    stride = g
    offset = 1
    while current > 1:
        if current <= x or (x+1) % current == 0 or not is_prime(current):
            return None
        assert current*stride == y+offset
        components.append(current)
        weights.append(stride)
        increment = current+1
        odd = increment // (increment & -increment)
        share = gcd(odd, remaining)
        remaining //= share
        nxt = odd//share
        if nxt > 1:
            offset += stride
            stride *= increment//nxt
        current = nxt
    if remaining != 1 or sum(weights) != 2**(b-a)-1:
        return None
    ratio = Fraction(2**(b-a)*(x+1), y+1)
    assert prod(Fraction(p+1,p) for p in components) == ratio
    return components


def classifications(limit):
    signatures = {a:signature(a) for a in range(1,limit+1)}
    accepted = []
    pairs = 0
    for b in range(2,limit+1):
        for a in range((b+1)//2,b):
            pairs += 1
            chain = additions(a,b)
            other = compatible(signatures[a],signatures[b])
            if other is not None:
                removed,added = other
                if removed or not fits_support(a,[],added) or not fits_support(b,added,[]):
                    other = None
            assert (chain is None) == (other is None), (a,b,chain,other)
            if chain is None:
                continue
            assert sorted(chain) == other[1]
            accepted.append((a,b))
            g = gcd(2**a+1, 2**b+1)
            if g <= 3:
                d = 1 if g == 1 else 2
                assert b-d >= a
                assert (b-d == a and len(chain) == 1) or additions(a,b-d) == chain[1:]
            else:
                h = gcd(a,b)
                u,v = a//h,b//h
                assert u % 2 == v % 2 == 1 and v >= 5 and is_prime(v)
                assert all(q in (2,v) for q,e in full_factors(h))
                assert b % 4 != 2 and b-a >= 8
    assert (1,2) in accepted and (5,8) in accepted and (9,13) in accepted
    assert all(b-a not in (6,7) for a,b in accepted)
    print(pairs,"nearby pairs independently compared;",len(accepted),"nested signatures",accepted)


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Enable assertions.")
    classifications(120)
