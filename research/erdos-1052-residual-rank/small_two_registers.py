"""Classify finite predecessor traces at small exact 3-exponents in the two-register case."""
from argparse import ArgumentParser
from fractions import Fraction
from functools import cache
from math import gcd
from pathlib import Path
import subprocess

from all_three_mass import ln2, log_interval
from missing_three_graph import W
from other_register_mass import relaxed_base


ln2 = cache(ln2)
SCHEDULE = ((21,12),(32,21),(46,32),(62,45),(80,62),(99,79),(113,94),(123,103))


def twos(x):
    return (x & -x).bit_length()-1


def first_stops(B):
    path=[3**B]
    bases={3}
    candidates=[]
    while True:
        x=path[0]+1
        v=x>>twos(x)
        if v in (1,3):
            return candidates,v
        if all(v%relaxed_base(q) for q in path[:-1]):
            candidates.append((v,tuple(path)))
        p=relaxed_base(v)
        if not p or p in bases:
            return candidates,None
        bases.add(p)
        path.insert(0,v)


def forest(d,paths,h,absent=()):
    fixed={relaxed_base(q) for path in paths for q in path}
    roots={1,3,d}
    parent,base={},{}
    pending=list(roots)
    while pending:
        x=pending.pop()
        q=2*x-1
        while q<2**h:
            if q>3 and q!=d and q not in absent and q%3 and (q%3==1 or x%3==0):
                p=relaxed_base(q)
                if p and p not in fixed:
                    parent[q],base[q]=x,p
                    if gcd(p,3*d)==1:
                        pending.append(q)
            q=2*q+1
    order=sorted(parent)
    ids={q:i for i,q in enumerate(order)}
    groups={p:i for i,p in enumerate(sorted(set(base.values())))}
    rows=[]
    for q in order:
        reg = 1 if parent[q]==3 else 2 if parent[q]==d else 0
        rows.append((ids.get(parent[q],-1),groups[base[q]],*log_interval(q),twos(q+1),reg))
    births=sum(x in roots for x in parent.values())
    lo,hi=ln2()
    for path in paths:
        for q in path:
            lower,upper=log_interval(q)
            lo-=upper
            hi-=lower
    lo-=Fraction((2*births+12)*W,2**h-1)
    return rows,lo,hi


def excludes(binary,rows,lo,hi,budget,cap3,capd):
    if hi<0 or lo>hi or min(budget,cap3,capd)<0:
        return True
    if not rows:
        return lo>0
    header=f'{len(rows)} {budget} {cap3} {capd}'
    lines=[header,*(' '.join(map(str,r)) for r in rows),
           f'{int(max(0,lo)//1)} {-int((-hi)//1)}']
    result=subprocess.run([binary,'--registers'],input='\n'.join(lines),text=True,capture_output=True)
    if result.returncode==1 and result.stdout.startswith('unresolved '):
        return False
    if result.returncode or not result.stdout.startswith('excluded '):
        raise ValueError(result.stderr or result.stdout)
    return True


def check_case(binary,B,d,path,extra=(),d_max=None,min_a=1,seed_threes=0):
    paths=(path,*extra)
    cost=sum(twos(q+1) for seq in paths for q in seq)
    roots=[(seq[0]+1)>>twos(seq[0]+1) for seq in paths]
    paid3,paidd=roots.count(3),roots.count(d)
    value=d
    v=0
    while value%3==0:
        value//=3
        v+=1
    infinity=10**7
    available=B-seed_threes
    maxd=(available-1)//v if v else infinity
    if d_max is not None:
        maxd=min(maxd,d_max)
    # Slice by the actual total multiplicity of d only when it consumes 3.
    pairs=[(available-v*t-paid3,t-paidd) for t in range(1,maxd+1)] if v else [(available-paid3,maxd-paidd)]
    unresolved=list(pairs)
    for h,k in SCHEDULE:
        rows,lo,hi=forest(d,paths,h)
        assert sum(row[4] for row in rows) + sum(map(len,paths)) < infinity
        assert sum(row[3] for row in rows) + max(0,hi) < 2**126
        later=[]
        for c3,cd in unresolved:
            if not excludes(binary,rows,lo-Fraction(W,2**k),hi,infinity,c3,cd):
                later.append((c3,cd))
                continue
            for a in range(max(min_a,cost-1),k):
                lower,upper=log_interval(2**a)
                if not excludes(binary,rows,lo-upper,hi-lower,a+1-cost,c3,cd):
                    later.append((c3,cd))
                    break
        unresolved=later
        if not unresolved:
            return h,k
    return None


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('binary',type=Path)
    parser.add_argument('exponents',nargs='*',type=int)
    args=parser.parse_args()
    assert __debug__
    exponents=args.exponents or [B for B in range(4,48) if B!=5]
    count=0
    for B in exponents:
        choices,ordinary_end=first_stops(B)
        assert ordinary_end is None,(B,ordinary_end)
        for d,path in choices:
            result=check_case(args.binary.resolve(),B,d,path)
            assert result is not None,(B,d,path)
            print(B,d,path,result,flush=True)
            count+=1
    print(f'Excluded {len(exponents)} exponents in {count} missing-predecessor cases.',flush=True)
