"""Exact upper bounds for at most five fixed residual primes, including 3 and 5."""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import isqrt, prod

LIMIT = 512
LARGE = 61


def prime(p):
    return p > 1 and all(p % d for d in range(2, isqrt(p) + 1))


def order_class(p):
    # Exact order of 2, for primes below 2*LIMIT.
    x, order = 2 % p, 1
    while x != 1:
        x, order = 2*x % p, order+1
    return (order & -order).bit_length()-1


def check(small, count_large):
    # Outside the small-prime set every fixed prime is at least LARGE.
    labels = {}
    for p in range(5, 2*LIMIT, 4):
        if p in small or not prime(p):
            continue
        k = order_class(p)
        if k < 2:
            continue
        x = p
        while x < 2*LIMIT:
            d = (x+1)//2
            u = d
            for q in small:
                while u % q == 0:
                    u //= q
            if u == 1:
                labels.setdefault(k, {}).setdefault(p, []).append((d,Q(x+1,x)))
            x *= p

    @cache
    def bounds(k, capacity):
        # -1 is unrestricted. Capacities 0 and 1 track simple residual components.
        full = Q(LARGE,LARGE-1)**count_large
        smooth = [1]
        for q,b in zip(small,capacity):
            full *= Q(q,q-1) if b == -1 else 1+Q(b,q)
            powers = [1]
            while powers[-1]*q <= LIMIT and (b == -1 or len(powers) <= b):
                powers.append(powers[-1]*q)
            smooth = [d*t for d in smooth for t in powers if d*t <= LIMIT]
        missing = full - sum(Q(1,d) for d in smooth)
        assert 0 <= missing < 2
        short = set(smooth)
        table = {0: Q(1)}
        for options in labels.get(k, {}).values():
            previous = tuple(table.items())
            for d, factor in options:
                if d not in short:
                    continue
                used = sum(1<<i for i,(q,b) in enumerate(zip(small,capacity)) if b==1 and d%q==0)
                for mask, value in previous:
                    if mask & used == 0:
                        key = mask | used
                        table[key] = max(table.get(key,0), value*factor)
        return max(table.values())/(1-missing/2)

    maximum = Q(0)
    # Exactly one exponent can be *designated* as divergent. Other divergent
    # coordinates may be relaxed to exponent at least two.
    for designated in range(len(small) + int(count_large>0)):
        for simple in product((False,True), repeat=len(small)):
            if designated<len(small) and simple[designated]:
                continue
            internal = (1+Q(1,LARGE))**(count_large-int(designated==len(small)))
            for i,(q,s) in enumerate(zip(small,simple)):
                if i!=designated:
                    internal *= 1+Q(1,q if s else q*q)
            capacity = [1 if s else -1 for s in simple]
            valid = True
            for q,s in zip(small,simple):
                if not s:
                    continue
                u = q+1
                while u%2==0:
                    u//=2
                for j,r in enumerate(small):
                    while u%r==0:
                        u//=r
                        if simple[j]:
                            capacity[j]-=1
                            if capacity[j]<0:
                                valid=False
                if u!=1 and (not count_large or u<LARGE):
                    valid=False
            if not valid:
                continue
            for k in set(labels) | {0,2,3}:
                if any(simple[i] and (q,k) in ((5,2),(17,3)) for i,q in enumerate(small)):
                    continue
                maximum=max(maximum,internal*bounds(k,tuple(capacity)))
    return maximum


def run():
    pool = [p for p in range(7,LARGE) if prime(p)]
    for size in range(2,6):
        cases = [(check((3,5)+other,size-2-h), (3,5)+other, size-2-h)
                 for h in range(size-1) for other in combinations(pool,h)]
        upper, small, large = max(cases)
        print(size,len(cases),upper,small,large,flush=True)
        assert upper < 2


if __name__ == '__main__':
    run()
