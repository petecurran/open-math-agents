"""Exact five-prime reciprocal-tail certificate at odd binary exponent."""
from itertools import combinations
from fractions import Fraction as F
from math import prod
from unrestricted_four import check, prime_range


def explore(n):
    target=F(1987,1000)
    pending=[((),n)]
    previous=3
    chosen=[]
    for B in (23,43):
        new=[]
        ps=prime_range(previous,B)
        for S,m in pending:
            for h in range(m+1):
                for extras in combinations(ps,h):
                    s=S+extras
                    w=check(s,m-h,B,512,128,True)
                    if w<=target:
                        chosen.append(w)
                    elif m>h:
                        new.append((s,m-h))
                    else:
                        raise AssertionError((s,w))
        print(B,'remaining ranges',len(new),'closed cases',len(chosen),flush=True)
        pending,previous=new,B
        if not pending:
            break
    assert not pending
    assert len(chosen)==436 and max(chosen)==F(48541479865417728,24491901575478487)
    A=prod(F(p,p-1) for p in (3,5,7,11,13))
    h=F(1,1000)
    correction=F(513,512)/(1-h)/(1-F(3,4)*A*h/(1-h))
    assert max(chosen)*correction<2
    print('largest exact product bound',max(chosen),flush=True)


if __name__=='__main__':
    explore(5)
