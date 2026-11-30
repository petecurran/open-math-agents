"""Exact, height-independent classification with three exceptions in the dyadic tower."""
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt, prod
from prime_power_period import TWO_BOUND

def f(x):
    return Q(x + 1, x)

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

def restricted_tail():
    # For order 2^s, p has the form 1+k*2^s and divides 2^(2^(s-1))+1.
    head_cost = Q(0)
    large_cost = Q(0)
    for s in range(1, 21):
        step = 1 << s
        threshold = step << 14
        for p in range(step+1, threshold, step):
            if pow(2, step//2, p) == p-1 and prime(p) and p not in (3,5,17):
                head_cost += Q(1, p**(2 if p%3==2 else 1))
        # Each unlisted prime in this level contributes at least s+14
        # bits to a product strictly below 2^(step/2+1).
        large_cost += Q(step//2+1, (s+14)*threshold)
    high_levels = Q(23, 1<<20)
    total = head_cost + large_cost + high_levels
    assert total < Q(1,10000)
    return total

def main():
    tail = restricted_tail()
    v = TWO_BOUND*prod(f(p*p)/f(p) for p in (17,257,641,65537))
    core = f(3)*f(5)*f(7)
    lower = Q(8192,4097)
    assert v*f(7)*f(13)*f(160) < lower
    # If q < 160 has dyadic order, that order divides 256, since ord <= q-1.
    options = sorted((p**e,p) for p in range(8,160) if prime(p) and pow(2,256,p)!=1
                     for e in range(1,4) if p**e<160 and (p%3!=2 or e%2==0))
    assert options[0] == (13,13)
    tested = 0
    for (x,p),(y,q) in combinations(options,2):
        if p == q:
            continue
        base = core*f(x)*f(y)
        for low,high in [(f(17**2),f(17**2)), (1,f(17**4))]:
            assert base*low >= 2 or base*high*Q(10000,9999) < lower, (x,y)
            tested += 1
    print(f"Dyadic tail < 1/10000 ({float(tail):.9f}); {tested} closed intervals excluded.")

if __name__ == '__main__':
    main()
