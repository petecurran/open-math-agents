"""Check both Gaussian norm factors and the prime-order witnesses at each layer."""
from math import gcd
from ternary_supplier_checks import factor, val


def norms(b):
    sign = 1 if b%8 in (1,7) else -1
    half = sign * (1 << ((b+1)//2))
    return (1 << b)+1-half, (1 << b)+1+half


def replay():
    for b in range(1, 1000, 2):
        lo, hi = norms(b)
        assert lo*hi == (1 << (2*b))+1 and gcd(lo, hi) == 1
        assert (lo%3,hi%3) == ((1,2) if b%8 in (1,3) else (2,1))
        for r in (5,7,13,23):
            left,right = norms(b*r)
            assert left%lo == right%hi == 0
            assert (left//lo)%3 == (right//hi)%3 == 2
    cases = ((5,1,3), (5,3,2), (7,1,2), (7,3,1), (13,1,1), (23,3,1))
    count = 0
    for r, u, h in cases:
        assert u%r
        final = (1 << (2*u*r**h))+1
        seen = set()
        for j in range(1,h+1):
            b = u*r**(j-1)
            old = (1 << (2*b))+1
            left,right = norms(b*r)
            l0,r0 = norms(b)
            hits = []
            for z in (left//l0, right//r0):
                ff = factor(z)
                chosen = [p for p,e in ff.items() if p%3 == 2 and e%2 and p!=r]
                for p in chosen:
                    assert old%p and p% (4*r**j) == 1
                    assert pow(2,4*r*b,p)==1 and pow(2,4*b,p)!=1
                    assert val(final,p)==ff[p] and p not in seen
                hits.extend(chosen)
            assert len(hits)>=1+(final%r!=0 or r%3==1)
            seen.update(hits)
            count+=1
    print('Verified 500 norm decompositions, 2000 integral quotient pairs and',
          count, 'completely factored prime layers.')


if __name__ == '__main__':
    assert __debug__
    replay()
