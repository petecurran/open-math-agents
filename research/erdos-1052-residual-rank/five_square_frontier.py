"""Explore the forty five-square profiles with exact lower/upper branching bounds."""
from collections import Counter
from functools import cache
from math import prod
from pathlib import Path
import argparse
import runpy

source = runpy.run_path(str(Path(__file__).with_name('five-square-supports.py')))
PRIMES = source['PRIMES']
SUPPORTS = source['enumerate_supports']()[1]
S = 10**20
LIMIT = PRIMES[-1]
MAX_COMPONENT = 10**19


def up(num, den):
    return (num+den-1)//den


@cache
def small_factors(n):
    # Omitted large prime factors only weaken the ledger and the binary budget.
    parts = []
    for p in PRIMES:
        if p*p>n:
            break
        if n%p==0:
            v = 0
            while n%p==0:
                v += 1
                n //= p
            parts.append((p,v))
    if 1<n<=LIMIT:
        parts.append((n,1))
    return tuple(parts)


def analyze(square_set, binary, depth, cutoff):
    initial = {p:1 for p in (3,5,7,13)} | {p:2 for p in square_set}
    counts = Counter()
    witnesses = []
    primes = [p for p in PRIMES if 2<p<=cutoff]
    cube_tail = up(8*S,cutoff**3) + up(8*S,60*cutoff**2)

    def visit(fixed, floors, left):
        counts['visited'] += 1
        full = {p:p**e for p,e in fixed.items()}
        demand = Counter()
        for q in full.values():
            for p,v in small_factors(q+1):
                demand[p] += v
        if binary:
            for p,v in small_factors(2**binary+1):
                demand[p] += v
        if any(demand[p]>e for p,e in fixed.items()):
            return
        others = {p for p in demand if p>2 and p not in fixed}
        slots = binary+1-demand[2]-len(others) if binary else len(primes)
        if slots<0:
            return
        num = prod(q+1 for q in full.values())
        den = prod(full.values())
        if binary:
            num *= 2**binary+1
            den *= 2**binary
        if num>2*den:
            return
        # For binary==0 the caller treats every a>=80 together.
        # Use a finite upper for the binary gain, and the exact lower of one.
        hi_num = num if binary else num*(2**80+1)
        hi_den = den if binary else den*2**80
        critical = tuple(p**(e-demand[p]+1) for p,e in fixed.items())
        must = []
        optional = []
        candidates = []
        for p in primes:
            if p in fixed:
                continue
            e = max(floors.get(p,3),demand[p])
            q = p**e
            while q<MAX_COMPONENT and (any((q+1)%d==0 for d in critical)
                                       or num*(q+1)>2*den*q):
                e += 1
                q *= p
            weight = up(S,q)
            (must if p in others else optional).append(weight)
            if q<MAX_COMPONENT:
                candidates.append((weight-up(S,q*p),p,e))
        total = cube_tail+sum(must)+sum(sorted(optional,reverse=True)[:slots])
        if hi_num*S<2*hi_den*(S-total):
            return
        if not candidates or left==0:
            counts['open'] += 1
            if len(witnesses)<2:
                witnesses.append((sorted(fixed.items()),sorted(floors.items())))
            return
        _,p,e = max(candidates)
        # Each permitted component equals this power, has higher exponent, or is absent.
        visit(fixed|{p:e},floors,left-1)
        visit(fixed,floors|{p:e+1},left-1)

    visit(initial,{},depth)
    return counts,witnesses


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--depth',type=int,default=5)
    parser.add_argument('--cutoff',type=int,default=500)
    parser.add_argument('--base',type=int,default=0)
    parser.add_argument('--large-only',action='store_true')
    opt = parser.parse_args()
    if not __debug__ or not (0 <= opt.depth and 17 <= opt.cutoff <= LIMIT):
        raise ValueError('Enable assertions and use a cutoff between 17 and the last tabulated prime.')
    intervals = [0] if opt.large_only else [0,*range(20,80,4)]
    for profile in SUPPORTS:
        if opt.base and profile[-1]!=opt.base:
            continue
        opens = []
        total = 0
        for a in intervals:
            cnt,_ = analyze(profile,a,opt.depth,opt.cutoff)
            total += cnt['visited']
            if cnt['open']:
                opens.append((a,cnt['open']))
        print('fifth',profile[-1],'nodes',total,'open (0 means a>=80)',opens,flush=True)
