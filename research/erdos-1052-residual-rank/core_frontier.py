"""Enumerate the possible simple-component forests for one fixed powerful core."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from heapq import heappop, heappush
from itertools import combinations
from math import isqrt, prod
from quant_replay import fac, odd


@cache
def divisors(n):
    ds=[1]
    for p,e in Counter(fac(n)).items():
        ds=[d*p**j for d in ds for j in range(e+1)]
    return sorted(ds)


@cache
def trial_primes(limit):
    sieve=bytearray([1])*(isqrt(limit)+1)
    sieve[:2]=bytes(2)
    for p in range(2,isqrt(len(sieve)-1)+1):
        if sieve[p]:
            sieve[p*p::p]=bytes((len(sieve)-1-p*p)//p+1)
    return [p for p in range(3,len(sieve),2) if sieve[p]]


@cache
def prime(x):
    if pow(2,x-1,x)!=1:
        return False
    for p in trial_primes(2**x.bit_length()):
        if p*p>x:
            break
        if x%p==0:
            return False
    return True


def profiles(core,limit,previous=0,initial=None):
    core_divs=divisors(core)
    core_primes=set(fac(core))
    forest=dict(initial or {})
    known=[]
    queue=[]
    def offer(d,children,spent):
        for v in core_divs:
            if core%(spent*v):
                continue
            n=2*v*d
            while n-1<=limit:
                x=n-1
                if x>previous and x>=3 and x not in core_primes and prime(x):
                    heappush(queue,(x,children,spent*v))
                n*=2
    def subsets(d,ch,used,cap,start):
        offer(d,ch,cap)
        bound=(limit+1)//(2*d)
        for i in range(start,len(known)):
            t=known[i]
            if t>bound:
                break
            ns,ls,sub,_=forest[t]
            if not used&ns and core%(cap*sub)==0:
                subsets(d*t,ch+(t,),used|ns,cap*sub,i+1)
    known.extend(sorted(forest))
    subsets(1,(),frozenset(),1,0)
    while queue:
        x,children,spent=heappop(queue)
        assert x not in forest
        nodes=frozenset({x}).union(*(forest[t][0] for t in children))
        leaves=frozenset().union(*(forest[t][1] for t in children)) if children else frozenset({x})
        # An exact abundance is determined by the vertices.
        value=prod(F(t+1,t) for t in nodes)
        forest[x]=nodes,leaves,spent,value
        subsets(x,(x,),nodes,spent,0)
        known.append(x)
    return forest


def core_data(c):
    ff=Counter(fac(c))
    assert all(e>=2 for e in ff.values())
    comps=[p**e for p,e in ff.items()]
    required=set()
    budget=c
    for x in comps:
        for p,e in Counter(fac(odd(x+1))).items():
            if p in ff:
                if budget%p**e:
                    return None
                budget//=p**e
            elif e>1 or p in required:
                return None
            else:
                required.add(p)
    return budget,required,prod(F(x+1,x) for x in comps)


@cache
def missing_leaves(remaining,limit):
    # Bound the denominator loss from leaves above the cutoff.
    loss=F(0)
    for d in divisors(remaining):
        power=2*d
        while power-1<=limit:
            power*=2
        # Fermat failure safely discards a candidate since this forest is simple.
        for _ in range(30):
            x=power-1
            if pow(2,x-1,x)==1 and pow(3,x-1,x) in (0,1):
                loss+=F(2,power)
            power*=2
        loss+=F(4,power)
    return loss


def configurations(forest,old,previous,budget,forbidden,limit):
    before=set().union(*(forest[r][0] for r in old))
    options=defaultdict(list)
    covers=defaultdict(list)
    # Already closed forcing trees have their own exact suppliers.
    for x,(ns,ls,spent,value) in forest.items():
        if budget%spent or ns&forbidden:
            continue
        inside={t for t in ns if t<=previous}
        if inside<=before and all(not inside&forest[r][0] or r in inside for r in old):
            touched=[r for r in old if r in ns]
            if touched:
                for r in touched:
                    covers[r].append(x)
            else:
                options[min(ls)].append(x)
    leaves=sorted(options)
    def walk(i,roots,used,left,val):
        if i==len(leaves):
            yield tuple(sorted(roots,key=lambda r:min(forest[r][1]))),left,val
            return
        yield from walk(i+1,roots,used,left,val)
        if leaves[i] in used:
            return
        for x in options[leaves[i]]:
            ns,ls,spent,value=forest[x]
            if not ns&used and left%spent==0:
                yield from walk(i+1,roots+[x],used|ns,left//spent,val*value)
    def required(missing,roots,used,left,val):
        if not missing:
            yield from walk(0,roots,used,left,val)
            return
        key=min(missing,key=lambda r:(len(covers[r]),r))
        for x in covers[key]:
            ns,ls,spent,value=forest[x]
            if not ns&used and left%spent==0:
                yield from required(missing-ns,roots+[x],used|ns,left//spent,val*value)
    yield from required(set(old),[],set(),budget,F(1))


@cache
def plausible_prime(x):
    return pow(2,x-1,x)==1 and pow(3,x-1,x) in (0,1)


def parent_bound(r,roots,forest,left,limit):
    terminal=min(forest[r][1])
    other=[t for t in roots if min(forest[t][1])>terminal]
    best=2*r*(limit+1)-1
    for count in range(len(other)+1):
        for sub in combinations(other,count):
            base=2*r*prod(sub)
            for d in divisors(left):
                n=base*d
                while n-1<=limit:
                    n*=2
                while n-1<best:
                    if plausible_prime(n-1):
                        best=n-1
                        break
                    n*=2
    return best


@cache
def binary_order_class(p):
    k=0
    u=odd(p-1)
    while pow(2,u,p)!=1:
        u*=2
        k+=1
    return k


def run(c,limits,amin=40,seed_roots=(),seed_debits=1,three_root_order=0,focused=False):
    data=core_data(c)
    if data is None:
        return []
    capacity,required,core_abundance=data
    if capacity%seed_debits or required&set(seed_roots):
        return []
    origins={p:'core' for p in required}
    origins.update((p,'seed') for p in seed_roots)
    required=required|set(seed_roots)
    capacity//=seed_debits
    forced=set(required)
    todo=list(required)
    while todo:
        x=todo.pop()
        core_abundance*=F(x+1,x)
        for p,e in Counter(fac(odd(x+1))).items():
            if c%p==0:
                if capacity%p**e:
                    return []
                capacity//=p**e
            elif e!=1 or p in forced:
                return []
            else:
                forced.add(p)
                origins[p]=x
                todo.append(p)
    if three_root_order and 3 in forced:
        z=origins[3]
        if not isinstance(z,int) or origins[z]!='seed' or binary_order_class(z)<three_root_order:
            return []
        three_root_order=0
    old=[()]
    records={}
    previous=0
    for limit in limits:
        if not focused:
            tree=profiles(c,limit)
        new=[]
        next_records={}
        for prior in old:
            if focused:
                tree=profiles(c,limit,previous,{x:records[x] for x in prior})
            for roots,left,value in configurations(tree,prior,previous,capacity,forced,limit):
                stop=None
                if three_root_order:
                    stop=next((r for r in roots if 3 in tree[r][0]),None)
                    if stop is None:
                        continue
                    if stop!=3 and ((stop+1)%3 or binary_order_class(stop)<three_root_order):
                        continue
                low=core_abundance*value
                if low>=2:
                    continue
                loss=missing_leaves(left,limit)
                if loss>=1:
                    new.append(roots)
                    next_records.update((x,tree[x]) for x in roots)
                    continue
                high=low*(1+F(1,2**amin))/(1-loss)
                live=[r for r in roots if r!=stop]
                if stop==3:
                    high*=F(limit+2,limit+1)
                rough=prod(F(y+1,y-1) for r in live for y in (max(limit+1,2*r-1),))
                if high*rough<2:
                    continue
                parents=[parent_bound(r,roots,tree,left,limit) for r in live]
                if high*prod(F(y+1,y-1) for y in parents)>=2:
                    new.append(roots)
                    next_records.update((x,tree[x]) for x in roots)
        print(c,limit,len(new),new[:3],flush=True)
        records=next_records
        old,previous=new,limit
        if not old:
            break
    return old


if __name__=='__main__':
    import sys
    run(int(sys.argv[1]),list(map(int,sys.argv[2:])) or [23,63,127,511,2000])
