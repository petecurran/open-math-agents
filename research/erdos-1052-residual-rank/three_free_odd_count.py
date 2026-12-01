"""Bound the number of odd primes of a unitary perfect number coprime to three."""

from argparse import ArgumentParser
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import isqrt, prod

TRACKED = (5,7,13,19)
GRID = 10**10
PRIME_LIMIT = 80000


def primes_through(n):
    flags = bytearray([1])*(n+1)
    for p in range(2,isqrt(n)+1):
        if flags[p]:
            flags[p*p::p] = bytes((n-p*p)//p+1)
    return [p for p in range(5,n+1,2) if flags[p]]


def upper_integer(n,d):
    return (GRID*n+d-1)//d


def payments(bins):
    paid=[0]*len(TRACKED)
    for b,(lo,hi) in zip(TRACKED,bins):
        if not lo or lo!=hi:
            continue
        increment=b**lo+1
        for j,q in enumerate(TRACKED):
            while increment%q==0:
                increment//=q
                paid[j]+=1
    return tuple(paid)


def multiplier(q,lo,hi):
    if hi is None:
        return F(1)
    if hi in (6,8):
        return F(801,800)
    return F(221,220) if q==13 else F(81,80)


def certify(count):
    ps=primes_through(PRIME_LIMIT)
    free=[(p, tuple(i for i,q in enumerate(TRACKED) if (p+1)%q==0),
           upper_integer(p*p+1,p*p)) for p in ps if p not in TRACKED]
    @cache
    def free_products(lambdas):
        weights=[]
        for p,indices,square in free:
            if p%3==1:
                penalty=prod((lambdas[i] for i in indices),start=F(1))
                simple=upper_integer((p+1)*penalty.denominator,p*penalty.numerator)
                weights.append(max(simple,square))
            else:
                weights.append(square)
        weights.sort(reverse=True)
        assert weights[count-1]>=upper_integer(PRIME_LIMIT+2,PRIME_LIMIT+1)
        # Only four consecutive decrements are needed for the tracked bases.
        values={count:prod(weights[:count])}
        for i in range(1,len(TRACKED)+1):
            values[count-i]=values[count-i+1]//weights[count-i]
        return values

    for a in range(2,48,2):
        assert F(2**a+1,2**a)*prod(F(6*j+2,6*j+1) for j in range(1,a+2))<2
    binary=F(2**48+1,2**48)
    even=[(0,0),(2,2),(4,8),(10,None)]
    general=[(0,0),(1,1),(2,2),(3,6),(7,None)]
    cases=impossible=0
    maximum=F(0)
    for bins in product(even,general,general,general):
        paid=payments(bins)
        if any(hi is not None and used>hi for (lo,hi),used in zip(bins,paid)):
            impossible+=1
            continue
        lambdas=tuple(multiplier(q,lo,hi) for q,(lo,hi) in zip(TRACKED,bins))
        prefactor=binary
        for q,(lo,hi),used,lam in zip(TRACKED,bins,paid,lambdas):
            if lo:
                prefactor*=F(q**lo+1,q**lo)
            if hi is not None:
                prefactor*=lam**(hi-used)
        slots=count-sum(lo>0 for lo,hi in bins)
        bound=prefactor*F(free_products(lambdas)[slots],GRID**slots)
        assert bound<2, (count,bins,float(bound))
        maximum=max(maximum,bound)
        cases+=1
    assert cases+impossible==500
    # The next even count exceeds count. The same lower bound applies to a.
    minimum=2*(count//2+1)
    powers=sorted(p if p%3==1 else p*p for p in ps)
    assert powers[minimum-1]<=PRIME_LIMIT
    size=(1<<minimum)*prod(powers[:minimum])
    decimal=(size.bit_length()*30103)//100000
    while 10**decimal>size:
        decimal-=1
    while 10**(decimal+1)<=size:
        decimal+=1
    print('Count ceiling excluded',count,'incompatible',impossible,'bounded',cases,
          'max abundance in billionths',(maximum*10**9).__ceil__(),
          'odd prime count and binary exponent at least',minimum,'n exceeds 10^',decimal)


if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('count',type=int,nargs='?',default=1100)
    args=parser.parse_args()
    if not __debug__ or args.count<5:
        raise ValueError('Use enabled assertions and a count of at least five.')
    certify(args.count)
