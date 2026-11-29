"""Bound the abundance of forests whose shared-prime reciprocal sum is small."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from heapq import heappop, heappush
from itertools import combinations
from math import prod, isqrt
from quant_replay import fac, odd

LIMITS=(511,2000,10000,40000,150000,600000,2000000,8000000,
        32000000,128000000,512000000,2048000000,8192000000)


@cache
def possible_prime_power(n):
    # Positive tests need only admit a superset. Fermat failure proves
    # compositeness. Then an exact integer power is necessary.
    if pow(2,n-1,n)==1 and pow(3,n-1,n) in (0,1):
        return True
    for e in range(2,n.bit_length()):
        if fac(e)!=(e,):
            continue
        lo,hi=1,2**((n.bit_length()+e-1)//e)
        while lo+1<hi:
            mid=(lo+hi)//2
            if mid**e<=n:
                lo=mid
            else:
                hi=mid
        if lo**e==n or hi**e==n:
            return True
    return False


def next_parent(r,roots,forest,limit):
    # Any additional odd child of a parent below 2*r*(limit+1)
    # belongs to the current forest. It must be one of its other roots.
    # An assigned parent keeps the smallest terminal of this tree.
    leaf=min(forest[r][2])
    others=[t for t in roots if min(forest[t][2])>leaf]
    best=2*r*(limit+1)-1
    for count in range(len(others)+1):
        for subset in combinations(others,count):
            z=2*r*prod(subset)
            while z-1<=limit:
                z*=2
            while z-1<best:
                if possible_prime_power(z-1):
                    best=z-1
                    break
                z*=2
    return best


def profiles(limit):
    # The subtree of each small component is forced by its increment.
    primes=bytearray([1])*(limit+1)
    primes[:2]=b'\0\0'
    for p in range(2,isqrt(limit)+1):
        if primes[p]:
            primes[p*p::p]=bytes((limit-p*p)//p+1)
    powers={}
    for p in range(3,limit+1,2):
        if primes[p]:
            x=p
            while x<=limit:
                powers[x]=p
                x*=p
    forest={}
    for x in sorted(powers):
        nodes={x}
        bases={powers[x]}
        leaves=set()
        for p,e in Counter(fac(odd(x+1))).items():
            child=p**e
            if child not in forest:
                break
            ns,bs,ls=forest[child]
            if bases&bs:
                break
            nodes.update(ns)
            bases.update(bs)
            leaves.update(ls)
        else:
            forest[x]=(frozenset(nodes),frozenset(bases),frozenset(leaves or {x}))
    return forest


def generated_profiles(limit):
    """Construct all possible subtrees by assembling disjoint child trees."""
    sieve=bytearray([1])*(isqrt(limit)+1)
    sieve[:2]=bytes(2)
    for p in range(2,isqrt(len(sieve)-1)+1):
        if sieve[p]:
            sieve[p*p::p]=bytes((len(sieve)-1-p*p)//p+1)
    primes=[p for p in range(3,len(sieve),2) if sieve[p]]
    def base(x):
        for p in primes:
            if p*p>x:
                break
            if x%p==0:
                while x%p==0:
                    x//=p
                return p if x==1 else 0
        return x
    candidates=[]
    def offer(d,children,bases):
        power=2*d
        while power-1<=limit:
            x=power-1
            if x>=3:
                p=base(x)
                if p and p not in bases:
                    heappush(candidates,(x,p,children))
            power*=2
    offer(1,(),set())
    forest={}
    known=[]
    while candidates:
        x,p,children=heappop(candidates)
        nodes=frozenset({x}).union(*(forest[t][0] for t in children))
        bs=frozenset({p}).union(*(forest[t][1] for t in children))
        ls=frozenset().union(*(forest[t][2] for t in children)) if children else frozenset({x})
        assert x not in forest
        forest[x]=(nodes,bs,ls)
        def subsets(d,children,used,start):
            offer(d,children,used)
            cap=(limit+1)//(2*d)
            for i in range(start,len(known)):
                t=known[i]
                if t>cap:
                    break
                if not (used&forest[t][1]):
                    subsets(d*t,children+(t,),used|forest[t][1],i+1)
        subsets(x,(x,),bs,0)
        known.append(x)
    return forest


def choices(forest,old_roots,previous):
    # Restrict new forests to one surviving forest at the previous cutoff.
    old_required=set().union(*(forest[r][0] for r in old_roots))
    compatible=[]
    for x,(ns,bs,ls) in forest.items():
        before={n for n in ns if n<=previous}
        if before<=old_required and all(not (before&forest[r][0]) or r in before for r in old_roots):
            compatible.append(x)
    leaves=sorted({l for x in compatible for l in forest[x][2]})
    by_leaf=defaultdict(list)
    for x in compatible:
        by_leaf[min(forest[x][2])].append(x)
    def visit(i,roots,used,taken):
        if i==len(leaves):
            if all(any(r in forest[x][0] for x in roots) for r in old_roots):
                yield tuple(roots)
            return
        leaf=leaves[i]
        yield from visit(i+1,roots,used,taken)
        if leaf in taken:
            return
        for x in by_leaf[leaf]:
            ns,bs,ls=forest[x]
            if not bs&used:
                yield from visit(i+1,roots+[x],used|bs,taken|ls)
    yield from visit(0,[],set(),set())


def explore(limits,a0=50,hden=10**11):
    assert max(limits)+1<hden
    survivors=[()]
    previous=0
    for limit in limits:
        forest=generated_profiles(limit)
        extra=F(hden-1,hden-3)
        # Sum over every odd Mersenne exponent j with 2^j-1>limit.
        j=3
        while 2**j-1<=limit:
            j+=2
        mersenne_tail=sum(F(1,2**(e-1)) for e in range(j,63,2)
                          if fac(e)==(e,) and possible_prime_power(2**e-1))
        extra/=1-mersenne_tail-F(4,3*2**62)
        extra*=1+F(1,2**a0)
        @cache
        def product_bounds(r):
            ns,bs,ls=forest[r]
            abundance=prod(F(x+1,x) for x in ns)
            parent=max(limit+1,2*r-1)
            extension=F(parent+1,parent-1)
            return abundance,abundance*extension
        new=[]
        for old in survivors:
            for roots in choices(forest,old,previous):
                if not any(3 in forest[r][0] and (5 in forest[r][0] or 11 in forest[r][0]) for r in roots):
                    continue
                low=prod(product_bounds(r)[0] for r in roots)
                if low>=2 or prod(product_bounds(r)[1] for r in roots)*extra<2:
                    continue
                parents=[next_parent(r,roots,forest,limit) for r in roots]
                if low*prod(F(y+1,y-1) for y in parents)*extra>=2:
                    new.append(roots)
        print(limit,'profiles',len(forest),'survivors',len(new),'first',new[:5],flush=True)
        assert len(new)==len(set(new))
        previous,survivors=limit,new
        if not new:
            break
    return survivors


def small_binary():
    from rank_classify import seeds
    tables=seeds()|seeds(True)
    maxima=[]
    answers=[]
    for a in range(1,50):
        if a>=10 and a%2:
            continue  # The odd-exponent argument in suppliers.md.
        seed=tables[a]
        maxima.append(max(p**v for p,v in seed.items()))
        known=set(seed)
        queue=[p**v for p,v in seed.items()]
        all_nodes=queue.copy()
        possible=True
        while queue and possible:
            x=queue.pop()
            ff=Counter(fac(odd(x+1)))
            if known & ff.keys():
                possible=False
            else:
                known.update(ff)
                new=[p**v for p,v in ff.items()]
                queue.extend(new)
                all_nodes.extend(new)
        if possible:
            n=2**a*prod(all_nodes)
            if (2**a+1)*prod(x+1 for x in all_nodes)==2*n:
                answers.append(n)
    assert max(maxima)==4278255361
    assert answers==[6,60,87360]


if __name__=='__main__':
    small_binary()
    assert profiles(40000)==generated_profiles(40000)
    assert not explore(LIMITS)
