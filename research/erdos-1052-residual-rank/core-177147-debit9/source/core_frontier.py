"""Enumerate the possible simple-component forests for one fixed powerful core."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache, lru_cache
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
    if x>10**11:
        # Sorenson and Webster (2017) give the exact first simultaneous
        # strong pseudoprime to these twelve bases.
        assert x<318665857834031151167461
        d=odd(x-1)
        s=((x-1)//d).bit_length()-1
        for base in (2,3,5,7,11,13,17,19,23,29,31,37):
            w=pow(base,d,x)
            if w in (1,x-1):
                continue
            for _ in range(s-1):
                w=w*w%x
                if w==x-1:
                    break
            else:
                return False
        return True
    if pow(2,x-1,x)!=1:
        return False
    for p in trial_primes(2**x.bit_length()):
        if p*p>x:
            break
        if x%p==0:
            return False
    return True


def profiles(core,limit,previous=0,initial=None,capacity=None):
    if capacity is None:
        capacity=core
    core_divs=divisors(capacity)
    core_primes=set(fac(core))
    forest=dict(initial or {})
    known=[]
    queue=[]
    def offer(d,children,spent):
        for v in core_divs:
            if capacity%(spent*v):
                continue
            n=2*v*d
            n <<= ((previous+1)//n).bit_length()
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
            if not used&ns and capacity%(cap*sub)==0:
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
def missing_leaves(remaining,limit,sharp=False):
    # Bound the denominator loss from leaves above the cutoff.
    loss=F(0)
    for d in divisors(remaining):
        power=2*d
        while power-1<=limit:
            power*=2
        # Fermat failure safely discards a candidate since this forest is simple.
        for _ in range(30):
            x=power-1
            if plausible_prime(x):
                weight = F(tail_weight(x), PATH_SCALE) if sharp else 2
                loss += F(weight, power)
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


@lru_cache(maxsize=250000)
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


# Measure the loss of a path above q in units of 1 / PATH_SCALE.
PATH_SCALE = 576


@lru_cache(maxsize=200000)
def tail_weight(q, depth=2):
    if depth == 0:
        return 2 * PATH_SCALE
    # A successor m*q-1 contributes lambda(m*q-1)/m. For m >= 8 this is <= 1/4.
    largest = PATH_SCALE // 4
    for m in (2, 4, 6):
        if plausible_prime(m*q-1):
            rounded_up = (tail_weight(m*q-1, depth-1) + m-1) // m
            largest = max(largest, rounded_up)
    return PATH_SCALE + largest


def path_upper(r, roots, forest, left, limit):
    terminal = min(forest[r][1])
    other = tuple(sorted(t for t in roots if min(forest[t][1]) > terminal))
    return extension_bound(r, other, left, limit)


@lru_cache(maxsize=50000)
def extension_bound(r, other, left, limit):
    # Any parent with a further unseen child has y+1 >= 2*r*(limit+1).
    best_num, best_den = 2*PATH_SCALE, 2*r*(limit+1)
    remaining_divisors = divisors(left)

    def subsets(base, start):
        nonlocal best_num, best_den
        for d in remaining_divisors:
            n = base*d
            if 2*PATH_SCALE*best_den <= best_num*n:
                break
            n <<= ((limit+1)//n).bit_length()
            while 2*PATH_SCALE*best_den > best_num*n:
                if plausible_prime(n-1):
                    weight = tail_weight(n-1)
                    if weight*best_den > best_num*n:
                        best_num, best_den = weight, n
                    # Every later candidate doubles n and lambda is at most two.
                    break
                n *= 2
        for j in range(start, len(other)):
            new_base = base*other[j]
            # Each extension has denominator at least its base, and lambda <= 2.
            if 2*PATH_SCALE*best_den <= best_num*new_base:
                break
            subsets(new_base, j+1)

    subsets(2*r, 0)
    return F(PATH_SCALE*best_den, PATH_SCALE*best_den-best_num)


@cache
def binary_order_class(p):
    k=0
    u=odd(p-1)
    while pow(2,u,p)!=1:
        u*=2
        k+=1
    return k


def run(c,limits,amin=40,seed_roots=(),seed_debits=1,three_root_order=0,focused=False,
        pay_three_order=0,extra_factor=F(1),sharp=False,required_simple=(),allocate=False,
        initial_frontier=None):
    if allocate:
        from budget_paths import can_reach_two, leaf_loss
        assert sharp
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
    if pay_three_order:
        assert c%3==0 and not three_root_order
        if any(p%3==2 and binary_order_class(p)>=pay_three_order for p in seed_roots):
            pay_three_order=0
    old=[()]
    records={}
    previous=0
    if initial_frontier is not None:
        previous,old=initial_frontier
        assert focused and all(k>previous for k in limits)
        records=profiles(c,previous,capacity=capacity)
        assert all(r in records for prior in old for r in prior)
    for limit in limits:
        if not focused:
            tree=profiles(c,limit,capacity=capacity)
        new=[]
        next_records={}
        for prior in old:
            if focused:
                tree=profiles(c,limit,previous,{x:records[x] for x in prior},capacity=capacity)
            for roots,left,value in configurations(tree,prior,previous,capacity,forced,limit):
                if any(q <= limit and q not in forced and all(q not in tree[r][0] for r in roots)
                       for q in required_simple):
                    continue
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
                def reaches_two(cap,omit,unknown):
                    loss=leaf_loss(cap,limit) if allocate else missing_leaves(cap,limit,sharp)
                    if loss>=1:
                        return True
                    base=low*extra_factor*(1+F(1,2**amin))
                    live=[r for r in roots if r!=omit]
                    if unknown:
                        base*=F(limit+2,limit+1)
                    high=base/(1-loss)
                    rough=prod(F(y+1,y-1) for r in live for y in (max(limit+1,2*r-1),))
                    if high*rough<2:
                        return False
                    if sharp:
                        if high*prod(path_upper(r,roots,tree,cap,limit) for r in live)<2:
                            return False
                        return not allocate or cap == 1 or can_reach_two(base,roots,omit,tree,cap,limit)
                    parents=[parent_bound(r,roots,tree,cap,limit) for r in live]
                    return high*prod(F(y+1,y-1) for y in parents)>=2
                if pay_three_order:
                    eligible=(r for r in roots if r%3==2 and binary_order_class(r)>=pay_three_order)
                    keep=(left%3==0 and reaches_two(left//3,None,True)) or any(
                        reaches_two(left,r,False) for r in eligible)
                else:
                    keep=reaches_two(left,stop,stop==3)
                if keep:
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
