"""Uniform reciprocal tail for odd binary exponent and four retained primes."""
from fractions import Fraction as F
from itertools import combinations
from math import prod
from unrestricted_four import check, prime_range


def run():
    pool=prime_range(3,23)
    maxima=[]
    for size in range(5):
        values=[check(S,size-h,23,512,128,True)
                for h in range(size+1) for S in combinations(pool,h)]
        maxima.append(max(values))
        print(size,len(values),max(values))
    A=prod(F(p,p-1) for p in (3,5,7,11))
    h=F(1,250)
    G=F(513,512)/(1-h)/(1-F(3,4)*A*h/(1-h))
    assert max(maxima)==F(785055744,397994737)
    assert G*max(maxima)<2


if __name__=='__main__':
    run()
