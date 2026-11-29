"""Exact certificate for nonconcentration on four residual primes, in even exponent."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import prod
from quant_replay import fac, key, odd

TARGET = F(3999,2000)
TAIL_DEN = 20000


def prime_range(low, high):
    return [q for q in range(low, high) if fac(q)==(q,)]


@cache
def odd_seed_base(x):
    if x<=1 or x%8 not in (1,3):
        return None
    ff=fac(x)
    p=ff[0]
    return p if p==ff[-1] and pow(2,odd(p-1),p)==p-1 else None


def check(S,m,B,X,C,binary_odd=False,large_supplier=False):
    # S lists the distinguished small primes. There are m more, all >= B.
    labels=[(1,())]
    for q in S:
        new=[]
        for d,exps in labels:
            x,e=d,0
            while x<=X:
                new.append((x,exps+(e,)))
                x,e=x*q,e+1
        labels=new
    groups={}
    for d,v in labels:
        if binary_odd:
            for multiplier in (2,4):
                x=multiplier*d-1
                p=odd_seed_base(x)
                if p is not None and p not in S:
                    groups.setdefault(1,{}).setdefault(p,[]).append((F(x+1,x),v))
        elif d>1:
            k,p=key(d)
            if k>=2 and p not in S:
                groups.setdefault(k,{}).setdefault(p,[]).append((F(2*d,2*d-1),v))
    options=[]
    for q in S:
        x,e=q,1
        qs=[]
        while x<C:
            ff=fac(odd(x+1))
            if all(r in S or (m>0 and r>=B) or r>=TAIL_DEN for r in ff):
                qs.append((F(x+1,x),F(1),e,ff))
            x,e=x*q,e+1
        qs.append((F(1),F(x+1,x),-1,()))
        options.append(qs)

    @cache
    def exterior(k,cap):
        A=F(B,B-1)**m
        for q,b in zip(S,cap):
            A*=F(q,q-1) if b<0 else sum(F(1,q**e) for e in range(b+1))
        def fits(v,u):
            return all(b<0 or e<=b for b,e in zip(u,v))
        small=sum(F(1,d) for d,v in labels if fits(v,cap))
        delta=A-small
        omitted=(F(3,4) if binary_odd else F(1,2))*delta
        assert 0<=omitted<1
        correction=1/(1-omitted)
        table=[(F(1),cap)]
        relaxed=F(1)
        for items in groups.get(k,{}).values():
            valid=[(w,v) for w,v in items if fits(v,cap)]
            relaxed*=max([F(1)]+[w for w,v in valid])
            if table is None:
                continue
            additions=[(old*w,tuple(b-e if b>=0 else -1 for b,e in zip(available,v)))
                       for old,available in table for w,v in valid if fits(v,available)]
            table.extend(additions)
            if len(table)>1500:
                table=None
        return correction,(None if table is None else sorted({z for z,b in table})),relaxed

    def families():
        if not large_supplier:
            yield options,m
            return
        if m:
            yield options,m-1
        for j,q in enumerate(S):
            cost=fac(odd(q+1))
            if any(r not in S and not (m and r>=B) for r in cost):
                continue
            special=options.copy()
            special[j]=[(F(1),F(1),-1,cost)]
            yield special,m

    maximum=F(0)
    rows=((row,slots) for choices,slots in families() for row in product(*choices))
    for row,free_slots in rows:
        lower=prod(x for x,f,b,cost in row)
        if lower>=2:
            continue
        uncertainty=F(B+1,B)**free_slots*prod(f for x,f,b,cost in row)
        cap=[b for x,f,b,cost in row]
        valid=True
        for x,f,b,cost in row:
            for r in cost:
                if r in S:
                    j=S.index(r)
                    if row[j][2]>=0:
                        cap[j]-=1
                        if cap[j]<0:valid=False
        if not valid:
            continue
        classes={1} if binary_odd else set(groups)|{0,2,3,4}
        for k in classes:
            remaining=cap.copy()
            compulsory=[(3,1)] if binary_odd else [(5,2),(17,3),(257,4)]
            for p,t in compulsory:
                if k==t and p in S:
                    j=S.index(p)
                    if row[j][2]>=0:
                        if binary_odd and row[j][2]==1:
                            break
                        remaining[j]-=1
                        if remaining[j]<0:break
            else:
                correction,values,relaxed=exterior(k,tuple(remaining))
                if values is None:
                    best=relaxed
                else:
                    from bisect import bisect_left
                    best=values[bisect_left(values,F(2)/lower)-1]
                maximum=max(maximum,lower*uncertainty*correction*best)
    return maximum


def verify_size(n):
    pending=[((3,),n-1)]
    earlier=7
    accepted=[]
    refined=[]
    for B in [31,61,151,307,601]:
        pool=prime_range(earlier,B)
        next_pending=[]
        for S,m in pending:
            for h in range(m+1):
                for rest in combinations(pool,h):
                    s=S+rest
                    w=check(s,m-h,B,2048,256)
                    if w>TARGET and m==h:
                        refined.append(s)
                        w=check(s,0,B,12000,8192)
                    if w<=TARGET:
                        accepted.append(w)
                    else:
                        assert m>h,(s,w)
                        next_pending.append((s,m-h))
        pending=next_pending
        earlier=B
    assert not pending,pending
    return len(accepted),max(accepted),refined


def no_three_bound(k):
    pos=prime_range(5,70)
    ones=[p for p in pos if p%3==1]
    twos=[p for p in pos if p%3==2]
    bounds=[]
    for plus in range(k+1):
        a,b=ones[:plus],twos[:k-plus]
        I=prod(1+F(1,p) for p in a)*prod(1+F(1,p*p) for p in b)
        ordinary=prod(F(p,p-1) for p in a+b)
        signed=prod(F(p,p-1) for p in a)*prod(F(p,p+1) for p in b)
        mass=F(ordinary+signed,2)-1
        assert 0<=mass<2
        bounds.append(I/(1-mass/2))
    return max(bounds)


if __name__=='__main__':
    for n in range(1,5):
        print(n,verify_size(n),flush=True)
    A=prod(F(p,p-1) for p in (3,5,7,11))
    h=F(1,TAIL_DEN)
    G=(1+F(1,2**16))/(1-h)/(1-A*h/(2*(1-h)))
    assert G*TARGET<2
    assert max(no_three_bound(k) for k in range(5))<=TARGET
