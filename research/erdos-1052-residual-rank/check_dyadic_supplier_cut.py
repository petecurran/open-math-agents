"""Exact supply-path, order, and product checks for the dyadic cut."""
from fractions import Fraction
from math import gcd, isqrt, prod


def is_prime(x):
    return x>=2 and all(x%d for d in range(2,isqrt(x)+1))


def low_ancestors(q, low, full):
    reached = {q}
    while True:
        before = len(reached)
        reached.update(p for p in low if any((full[p]+1)%r==0 for r in tuple(reached)))
        if len(reached)==before:
            return reached


def known_examples():
    examples = [
        {2:1,3:1}, {2:2,3:1,5:1}, {2:1,3:2,5:1},
        {2:6,3:1,5:1,7:1,13:1}, {2:18,3:1,5:4,7:1,11:1,13:1,
        19:1,37:1,79:1,109:1,157:1,313:1},
    ]
    levels = paths = 0
    for fs in examples:
        a = fs[2]
        full = {p:p**e for p,e in fs.items() if p!=2}
        assert (2**a+1)*prod(x+1 for x in full.values())==2**(a+1)*prod(full.values())
        for t in range(1,a.bit_length()):
            m = 2**t
            if a%m:
                continue
            high = {p for p in full if p%(2*m)==1}
            low = set(full)-high
            active = {p for p in full if fs[p]%m}
            frozen = set(full)-active
            assert high & active
            for q in low:
                ancestors = low_ancestors(q,low,full)
                assert any(any((full[r]+1)%v==0 for v in ancestors) for r in high&active)
                paths += 1
            P = prod(full[r] for r in high&active)
            D = prod(full[r] for r in low&frozen)
            bound = Fraction((2**a+1)*D,2**len(frozen))*prod(
                Fraction(full[r]+1,full[r]) for r in frozen)
            assert P>=bound
            assert 2**a+1 <= 2**len(high&frozen)*P
            levels += 1
    return levels,paths


def order_grid():
    checks=0
    for p in range(3,251,2):
        if not is_prime(p):
            continue
        for b in range(2,55):
            if gcd(p,b)!=1:
                continue
            for e in range(2,65,2):
                if pow(b,e,p)!=p-1:
                    continue
                dyadic=e & -e
                assert (p-1)%(2*dyadic)==0
                checks+=1
    return checks


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    print('Positive divisor tests:',order_grid())
    print('Known-solution levels and low roots:',known_examples())
    assert 2*(11*19*31)**2-1==83954881
