"""Verify a uniform mass lower bound after any three unrestricted exceptions."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from dyadic_three import f, prime, restricted_tail
from prime_power_period import TWO_BOUND

def main():
    assert restricted_tail() < Q(1,10000)
    slack = Q(4000,3999)
    r5,r6,r12 = (Q(2**(a+1),2**a+1) for a in (5,6,12))
    v = TWO_BOUND*prod(f(p*p)/f(p) for p in (17,257,641,65537))
    assert slack*TWO_BOUND*f(9)/f(3)*f(7)*f(11)*f(13) < r5
    assert slack*TWO_BOUND*f(17**2)/f(17)*f(25)/f(5)*f(7)*f(11)*f(13) < r5
    assert slack*v*f(13)*f(19)*f(31) < r6
    assert slack*v*f(7)*f(13)*f(200) < r12
    options = sorted((p**e,p) for p in range(8,200) if prime(p) and pow(2,256,p)!=1
                     for e in range(1,4) if p**e<200 and (p%3!=2 or e%2==0))
    tested = 0
    for (x,p),(y,q) in combinations(options,2):
        if p==q:
            continue
        base = f(3)*f(5)*f(7)*f(x)*f(y)
        for low,high in [(f(17**2),f(17**2)),(1,f(17**4))]:
            assert base*low >= 2 or base*high*Q(10000,9999)*slack < r12
            tested += 1
    print(f"All {tested} intervals and forcing steps permit outside residual mass 1/4000.")

if __name__=='__main__':
    main()
