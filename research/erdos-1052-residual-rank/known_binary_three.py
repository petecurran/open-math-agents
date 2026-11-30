"""One binary component replaced by a binary component and two fresh odd prime powers."""
from math import gcd, isqrt
from functools import cache
from known_odd_splits import KNOWN, factors


def odd_prime_powers_below(bound):
    prime = bytearray([1])*bound
    prime[:2] = b'\0\0'
    for p in range(2,isqrt(bound-1)+1):
        if prime[p]:
            prime[p*p::p]=bytes((bound-1-p*p)//p+1)
    values = []
    for p in range(3,bound,2):
        if prime[p]:
            pe = p
            while pe < bound:
                values.append(pe)
                pe *= p
    return sorted(values)


@cache
def power_of_one_prime(n):
    return len(set(factors(n)))==1


def classify(n):
    x = n & -n
    cofactor = n//x
    rows=[]
    largest_test=0
    # k >= 2 since each new odd component spends at least one copy of two.
    # If both odd components were at least 4*x, even taking all three
    # components equal to 4*x gives too little abundance.
    assert (4*x+1)**3*x < (4*x)**3*(x+1)
    for z in odd_prime_powers_below(4*x):
        if z<=x or gcd(z,cofactor)>1:
            continue
        num,den=(x+1)*z,x*(z+1)
        diff=num-den
        divisor=gcd(num,den)
        num,den,diff=num//divisor,den//divisor,diff//divisor
        # (diff*y-den)*(diff*w-den)=num*den. Here y is the binary power.
        y=4*x
        upper=(den+num*den)//diff
        while y<=upper:
            term=diff*y-den
            if term>0:
                w,rem=divmod(den*(y+1),term)
                if rem==0 and w>z and w%2==1 and gcd(w,z*cofactor)==1:
                    largest_test=max(w,largest_test)
                    if power_of_one_prime(w):
                        assert x*(z+1)*(y+1)*(w+1)==(x+1)*z*y*w
                        rows.append((y,z,w,cofactor*y*z*w))
            y*=2
    return rows,largest_test


if __name__=='__main__':
    assert classify(16)[0] == [(64,25,169,270400)]
    all_rows=[]
    for n in KNOWN:
        rows,max_w=classify(n)
        all_rows.extend((n,*row) for row in rows)
        print(n,rows,'largest trial-divided candidate',max_w,flush=True)
    assert all_rows == [(60,64,7,13,87360)]
