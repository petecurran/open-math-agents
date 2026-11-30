"""Enumerate compatible prime factors and frozen terminal paths for d."""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from math import gcd
from pathlib import Path

from five_register_factors import FIXED, LIMIT, MERSENNE, ordinary
from small_two_registers import check_case, relaxed_base


def smooth_choices(ordinary_routes):
    primes=sorted(set(ordinary_routes)|set(MERSENNE)|{3})
    def descend(first,d,fac):
        if d>2048:
            yield d,tuple(fac)
        for i in range(first,len(primes)):
            p=primes[i]
            if d*p>=LIMIT:
                break
            value=d*p
            e=1
            cap=1 if p==3 else 30 if p in MERSENNE else max(v for v,path in ordinary_routes[p])
            while e<=cap and value<LIMIT:
                if value%3==0 and value>=2**27:
                    break
                fac.append((p,e))
                yield from descend(i+1,value,fac)
                fac.pop()
                value*=p
                e+=1
    return descend(0,1,[])


def terminal_choices(d,fac,ordinary_routes):
    # The 3-component already has its own frozen path. Allow every exponent
    # for Mersenne factors to cover their remaining odd-prime possibility.
    small=[(p,v) for p,v in fac if p!=3 and p not in MERSENNE]
    options=[[(e//v,path) for e,path in ordinary_routes[p] if e>=v and d not in path]
             for p,v in small]
    for chosen in product(*options):
        paths=[path for cap,path in chosen]
        flat=[relaxed_base(q) for path in paths for q in path]
        if len(flat)!=len(set(flat)):
            continue
        if any(gcd(d,relaxed_base(q))>1 for path in paths for q in path[:-1]):
            continue
        if d%11==0 and d%19==0:
            continue
        extra3={path[0] for path in paths if (path[0]+1)//((path[0]+1)&-(path[0]+1))==3
                and path[0] not in (5,11,23)}
        if len(extra3)>int(d%3!=0):
            continue
        caps=[cap for cap,path in chosen]
        if d%3==0:
            caps.append(1)
        yield tuple(paths),min(caps) if caps else None


def enumerate_cases():
    ordinary_routes=ordinary()
    for d,fac in smooth_choices(ordinary_routes):
        for paths,cap in terminal_choices(d,fac,ordinary_routes):
            yield d,paths,cap


def verify(binary=None):
    tags=Counter()
    distinct=set()
    for d,paths,cap in enumerate_cases():
        distinct.add(d)
        tags[len(paths)]+=1
        if binary:
            result=check_case(binary,5,d,FIXED,extra=paths,d_max=cap,min_a=7,seed_threes=1)
            assert result,(d,paths,cap)
            if sum(tags.values())%1000==0:
                print('checked',sum(tags.values()),flush=True)
    print('Terminal choices by path count',sorted(tags.items()),'total',sum(tags.values()),flush=True)
    print('Distinct d',len(distinct),flush=True)
    assert dict(tags)=={0:19,1:392,2:2768,3:4482,4:2156,5:186,6:1}


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('binary',type=Path,nargs='?')
    args=parser.parse_args()
    assert __debug__
    verify(args.binary.resolve() if args.binary else None)
