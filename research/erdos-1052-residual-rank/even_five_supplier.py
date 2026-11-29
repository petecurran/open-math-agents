"""Exact interval cover with one compulsory very large odd-exponent supplier."""
from fractions import Fraction as F
from itertools import combinations
from math import prod
from unrestricted_four import check, prime_range, no_three_bound


def binary_budget():
    # All primes in the five-prime head are <40000. This branch contains 3.
    ps=prime_range(5,40000)
    def val(p):
        n=p+1
        return (n&-n).bit_length()-1
    maximum=2+sum(sorted((val(p) for p in ps),reverse=True)[:4])
    assert maximum==48
    exteriors=[p for p in ps if p%4==1]
    assert prod(exteriors[:23])>2**140+1
    assert max(no_three_bound(k) for k in range(7))*(1+F(1,2**16))<2
    # At a=140, u>=141-22-48=71. Each increase of a by two adds at
    # most one permissible exterior prime to the primorial budget.
    # Binary, exceptional q and its large supplier are bounded jointly.
    assert (1+F(1,2**65))**3*F(199999999,100000000)<2


def explore():
    target=F(199999999,100000000)
    pending=[((3,),4)]
    previous=7
    total=0
    worst=F(0)
    for B in (23,43,83,151,307,601,1201,3001,10007):
        new=[]
        primes=prime_range(previous,B)
        for S,m in pending:
            for h in range(m+1):
                for extra in combinations(primes,h):
                    s=S+extra
                    w=check(s,m-h,B,1024,256,large_supplier=True)
                    if w>target:
                        w=check(s,m-h,B,16384,8192,large_supplier=True)
                    if w<=target:
                        total+=1
                        worst=max(worst,w)
                    elif m>h:
                        new.append((s,m-h))
                    else:
                        raise AssertionError((s,w))
        print(B,'closed',total,'pending',len(new),'largest',worst,flush=True)
        previous,pending=B,new
        if not pending:
            break
    assert not pending,pending
    assert total==20457 and worst==F(1024505167085568,512262506801777)
    return total,worst


if __name__=='__main__':
    binary_budget()
    explore()
