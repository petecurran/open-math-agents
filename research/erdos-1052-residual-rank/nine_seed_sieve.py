"""Evaluate the necessary order conditions for a second missing value of 9."""
from argparse import ArgumentParser
from fractions import Fraction
from math import isqrt, prod


def least_factors(limit):
    factors = list(range(limit+1))
    for p in range(2,isqrt(limit)+1):
        if factors[p] == p:
            for v in range(p*p,limit+1,p):
                if factors[v] == v:
                    factors[v] = p
    return factors


def half_orders(limit):
    spf = least_factors(limit)
    forbidden = {1:{5:5}, 2:{17:17}}
    for q in range(5, limit+1, 6):
        if spf[q]!=q:
            continue
        if pow(2,q-1,q*q) == 1:
            continue
        order = remaining = q-1
        while remaining>1:
            p = spf[remaining]
            while remaining%p == 0:
                remaining //= p
            while order%p == 0 and pow(2,order//p,q)==1:
                order //= p
        twos = order & -order
        if twos not in (4,8):
            continue
        k = 1 if twos==4 else 2
        if q != (5 if k==1 else 17):
            odd = order//twos
            assert odd>1 and odd%3
            forbidden[k].setdefault(odd,q)
    return spf,forbidden


def report(limit):
    spf, forbidden = half_orders(limit)
    for k, values in forbidden.items():
        primes = sorted(m for m in values if spf[m]==m)
        density = prod(Fraction(m-1,m) for m in primes)
        floors = sorted(m for m in values if m<=125 and all(m%v for v in values if v<m))
        print('k',k,'forbidden prime divisors',len(primes),'density upper per million',
              -(-1000000*density.numerator//density.denominator),flush=True)
        print('small minimal forbidden divisors and witnesses',[(m,values[m]) for m in floors],flush=True)


def verify(limit=1000000):
    # The density proof only needs the listed prime exclusions. Check the
    # witnesses directly without using their computed exact order.
    assert limit==1000000
    _, forbidden = half_orders(limit)
    def prime(n):
        return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
    for k,expected,bound in ((1,3429,310481),(2,509,583530)):
        only = 5 if k==1 else 17
        candidates = [(m,q) for m,q in forbidden[k].items() if prime(m)]
        assert len(candidates) == expected
        numerator,denominator=1,1
        for m,q in candidates:
            assert m%2 and prime(q) and q%3==2
            if q==only:
                assert m==q
            else:
                assert pow(2,(1<<k)*m,q)==q-1 and pow(2,q-1,q*q)!=1
            numerator*=m-1
            denominator*=m
        assert (bound-1)*denominator < 1000000*numerator <= bound*denominator
        print('Independently checked',expected,'prime exclusions at k=',k,flush=True)


if __name__=='__main__':
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('limit',type=int,nargs='?',default=1000000)
    ap.add_argument('--verify',action='store_true')
    args=ap.parse_args()
    if args.verify:
        assert __debug__
        verify(args.limit)
    else:
        report(args.limit)
