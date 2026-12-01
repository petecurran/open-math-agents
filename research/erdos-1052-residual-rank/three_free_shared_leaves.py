"""Prove lower bounds on the number of shared odd primes when 3 does not divide n."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from functools import cache, lru_cache
from math import isqrt, prod

from seed_prime_orders import prime_factors

LEAF_LIMIT = 4096
BINARY = F(257, 256)  # The direct check covers a=2,4,6.


@cache
def power_base(n):
    factors = prime_factors(n)
    return factors[0] if len(set(factors)) == 1 else None


@cache
def path_bound(x, shared, depth):
    """Upper bound along one path from x toward its root."""
    if depth == 0:
        return F(x+1, x-1)
    own = F(x+1, x)
    if power_base(x) in shared:
        return own
    # Each parent satisfies y+1=h*x with h even and h=2 modulo 3.
    tail = F(20*x, 20*x-2)
    for h in (2, 8, 14):
        y = h*x-1
        if power_base(y) is not None and y not in shared:
            tail = max(tail, path_bound(y, shared, depth-1))
    return own*tail


@lru_cache(maxsize=512)
def smooth_odds(shared):
    if not shared:
        return (1,)
    p = shared[-1]
    ds = []
    for d in smooth_odds(shared[:-1]):
        while 2*d <= LEAF_LIMIT:
            ds.append(d)
            d *= p
    return tuple(ds)


def small_leaf_bound(shared):
    """Allow all leaves with odd successor part supported on the named primes."""
    tail = 2*prod((F(p,p-1) for p in shared), start=F(1))
    by_base = {}
    for d in smooth_odds(shared):
        m = 2*d
        while m <= LEAF_LIMIT:
            tail -= F(2,m)
            x = m-1
            if x>1 and x%3 == 1 and x not in shared:
                b = power_base(x)
                if b is not None:
                    by_base[b] = max(by_base.get(b, F(1)), path_bound(x,shared,3))
            m *= 2
    assert 0 <= tail < 1
    path_bound.cache_clear()
    return prod(by_base.values(),start=F(1))/(1-tail)


def unknown_loss(shared, q, slots, rest):
    # Charge every leaf having a prime outside the named set, with y+1=2^u d.
    return 2*prod((F(p,p-1) for p in shared),start=F(1))*(F(q,q-1)**slots/(1-rest)-1)


def check_count(limit, rest):
    counts = Counter()
    largest = 0
    max_full = (F(0), ())
    def search(shared):
        nonlocal largest, max_full
        counts[len(shared)] += 1
        size = BINARY*small_leaf_bound(shared)
        # This includes a possible solution with precisely these shared primes.
        residual = unknown_loss(shared,5,0,rest)
        assert size < 2*(1-residual), (shared,float(size),float(residual))
        if len(shared)==limit:
            max_full = max(max_full,(size/(1-residual),shared))
            return
        q = shared[-1]+2 if shared else 5
        while True:
            loss = unknown_loss(shared,q,limit-len(shared),rest)
            if size < 2*(1-loss):
                break
            if all(q%d for d in range(2,isqrt(q)+1)):
                largest = max(largest,q)
                search(shared+(q,))
            q += 2
    search(())
    print('Named primes',limit,'residual reciprocal budget',rest,'prefixes',dict(sorted(counts.items())),
          'largest prime visited',largest,'worst completed prefix',max_full[1],
          'upper bound in millionths',(max_full[0]*10**6).__ceil__(),flush=True)


def small_binary():
    # Distinct odd components are 1 mod 6 and exceed 1. There are at most a+1.
    for a in (2,4,6):
        odd = prod(F(6*j+2,6*j+1) for j in range(1,a+2))
        assert F(2**a+1,2**a)*odd < 2


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('limit',type=int,nargs='?',default=5)
    parser.add_argument('--rest',type=F,default=F(0))
    args = parser.parse_args()
    if not __debug__ or args.limit < 1 or not 0 <= args.rest < 1:
        raise ValueError('Use enabled assertions and a positive limit.')
    small_binary()
    check_count(args.limit,args.rest)
