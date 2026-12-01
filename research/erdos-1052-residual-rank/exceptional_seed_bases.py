"""Bound abundancy when all odd successors have their odd divisors in a small exceptional set."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations,product
from math import prod
from pathlib import Path
import json
from check_ternary_closure import certify_primes
from outside_seed_census import complete, weight
from seed_prime_orders import primes, order, prime_factors

BINARY = F(65537,65536)
QMIN = 1499
HEAD = 10000
MAX_E = 5


def gain(q):
    return F(q+1,q)


def geometric(p):
    return F(p,p-1)


def twos(n):
    return (n&-n).bit_length()-1


def large_two(small=313):
    values=[]
    for p, coef, small_gains in [(5,F(3,4),F(8,5)),(3,F(1,2),F(4,3)),(3,F(3,4),F(10,9))]:
        for k in (1,2):
            # One or two exceptional primes at least small, and just one below.
            mass = coef*(geometric(p)*geometric(small)**k-1)
            upper=BINARY*small_gains*gain(small)**k/(1-mass)
            assert upper<2
            values.append(upper)
    return values


@cache
def variant(p,e,other,tail_min=0):
    if e==0:
        return 0,None
    n=p**e+1
    n>>=twos(n)
    used=0
    while n%other==0:
        used+=1
        n//=other
    if n==1:return used,None
    fs=prime_factors(n)
    if tail_min:
        return (used,None) if min(fs)>=tail_min else (used,False)
    if len(set(fs))==1 and fs[0]>=QMIN:return used,fs[0]
    return used,False


@cache
def prime_base(n):
    if n<3 or n%2==0:return False
    return prime_factors(n)==(n,)


@cache
def head(p,t):
    terms=[]
    mass=F(0)
    i=0;pi=1
    while pi<=HEAD:
        j=0;z=pi
        while z<=HEAD:
            mass+=F(1,z)
            for w in (1,2):
                r=(1<<w)*z-1
                if r in (p,t) or not prime_base(r):continue
                index=order(r)
                if index%2==0:
                    terms.append((twos(index)-1,r,i,j,index//2))
            j+=1;z*=t
        i+=1;pi*=p
    return terms,geometric(p)*geometric(t)-mass


def check_pair(p,t,tail_min=0):
    tail_product = geometric(tail_min or QMIN)
    tail_gain = tail_product if tail_min else gain(QMIN)
    # This loose bound leaves only pairs with a small first prime.
    if p>=5:
        m=F(3,4)*(geometric(p)*geometric(t)*tail_product-1)
        if m<1 and BINARY*F(4,3)*gain(p)*gain(t)*tail_gain<2*(1-m):
            return set(),[]
    terms,rem=head(p,t)
    forced=set();unresolved=[]
    for e,f in product(range(MAX_E+1),repeat=2):
        ut,lq=variant(p,e,t,tail_min);up,rq=variant(t,f,p,tail_min)
        if lq is False or rq is False or lq and rq and lq!=rq:continue
        if e and up>e or f and ut>f:continue
        if lq or rq:
            forced.add(lq or rq)
            continue
        outer=BINARY*gain(p**(e or MAX_E+1))*gain(t**(f or MAX_E+1))*tail_gain
        classes={0,1,*[a for a,*_ in terms]}
        classes.add(max(max(classes),twos(p-1),twos(t-1))+1)
        for alpha in sorted(classes):
            paid=[]
            for base,ex in [(p,e),(t,f)]:
                o=order(base)
                inevitable=o==2**(alpha+1)
                paid.append(int(inevitable))
            if e==1 and paid[0] or f==1 and paid[1]:continue
            ip=e-up-paid[0] if e else None
            jt=f-ut-paid[1] if f else None
            if (ip is not None and ip<0) or (jt is not None and jt<0):continue
            eligible=[]
            for a,r,i,j,half in terms:
                if a!=alpha or (ip is not None and i>ip) or (jt is not None and j>jt):continue
                if e==1 and pow(2,half,p)==p-1 or f==1 and pow(2,half,t)==t-1:continue
                eligible.append((r,i,j))
            coef=F(3,4) if alpha==0 else F(1,2)
            missing=coef*(rem+geometric(p)*geometric(t)*(tail_product-1))
            if outer*prod(gain(r) for r,i,j in eligible)<2*(1-missing):continue
            states={(0,0):F(1)}
            for r,i,j in eligible:
                extra={}
                for (a,b),value in states.items():
                    if ip is not None and a+i>ip or jt is not None and b+j>jt:continue
                    key=(a+i if ip is not None else 0,b+j if jt is not None else 0)
                    extra[key]=max(extra.get(key,0),value*gain(r))
                for key,val in extra.items():states[key]=max(states.get(key,0),val)
            if outer*max(states.values())>=2*(1-missing):
                unresolved.append((p,t,e,f,alpha,eligible))
    return forced,unresolved


def run(seed_path, gp):
    print("Two exceptional bases, and two large out of three:",large_two(),flush=True)
    closed_sets=set();unresolved=[]
    for p,t in combinations(primes(312),2):
        qs,bad=check_pair(p,t)
        closed_sets.update((p,t,q) for q in qs)
        unresolved.extend(bad)
    print("Forced triples",len(closed_sets),"open profiles",len(unresolved),flush=True)
    assert not unresolved, unresolved
    assert len(closed_sets)==49
    data=json.loads(seed_path.read_text())
    max_a=max(5,2*max(sum(weight(p) for p in bases) for bases in closed_sets))
    seeds={a:Counter(data[str(a)]) for a in range(1,max_a+1)}
    for a,fs in seeds.items():
        assert prod(p**e for p,e in fs.items())==(1<<a)+1
    certify_primes(set().union(*(set(t) for t in closed_sets),*(fs.keys() for fs in seeds.values())),gp)
    answers=set()
    attempted=states=0
    for bases in sorted(closed_sets):
        budget=sum(weight(p) for p in bases)
        for a in range(1,max(5,2*budget)+1):
            seed=seeds[a]
            if a+1>budget+sum(weight(p) for p in seed if p not in bases):continue
            hits,count=complete(a,bases,seed)
            answers.update(hits)
            states+=count
            attempted+=1
    assert answers <= {6,60,90,87360}
    print("Finite triples binary ceiling",max_a,"assignments",attempted,"states",states,
          "numbers",sorted(answers),flush=True)


if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('--gp',default='gp')
    parser.add_argument('--seeds',type=Path,default=Path('outside-seed-factors.json'))
    args=parser.parse_args()
    if not __debug__:raise ValueError("Enable assertions.")
    run(args.seeds,args.gp)
