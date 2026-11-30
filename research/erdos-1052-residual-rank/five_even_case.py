"""Replay the parity restriction on v2(n) in the B=5, two-predecessor case."""
from argparse import ArgumentParser
from fractions import Fraction
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

from five_fermat_traces import FIXED, LIMIT, routes
from small_two_registers import W, check_case, excludes, forest, log_interval


LOW_SEEDS = {2:17,3:257,4:65537,5:641,6:274177,7:59649589127497217,
             8:1238926361552897,9:2424833,10:45592577,11:319489,
             12:114689,13:2710954639361}
HIGH_SEEDS = {(18,13631489),(19,70525124609),(21,4485296422913),
              (23,167772161),(25,25991531462657),(36,2748779069441)}


@cache
def certify_prime(p):
    if p<1000000:
        assert p>=2 and all(p%i for i in range(2,isqrt(p)+1)),p
        return
    # GNU factor supplies hints. Lucas's criterion verifies each claimed prime.
    head, factors=check_output(['factor',str(p-1)],text=True).split(':')
    factors=list(map(int,factors.split()))
    assert int(head)==p-1 and min(factors)>=2 and prod(factors)==p-1
    for q in set(factors):
        certify_prime(q)
    assert any(pow(g,p-1,p)==1 and all(gcd(pow(g,(p-1)//q,p)-1,p)==1
               for q in set(factors)) for g in range(2,200)),p


def check_gap(binary, absent, cap, g, h, k):
    rows,lo,hi=forest(2**(h+1),(FIXED,),h,absent)
    lo-=Fraction(2*W,2**g-2)
    budget=sum(r[4] for r in rows)
    assert budget<2**30 and sum(r[3] for r in rows)+max(0,hi)<2**126
    assert excludes(binary,rows,lo-Fraction(W,2**k),hi,budget,cap,0)
    for a in range(7,k):
        seedlo,seedhi=log_interval(2**a)
        assert excludes(binary,rows,lo-seedhi,hi-seedlo,a+1-8,cap,0),(a,absent,cap,g)


def low_bounds(binary):
    # The completed 3^5 path consumes 8 units of v2, so a>=7.
    assert all(d not in (1,3,83) for _,d,_ in routes(83))
    count=0
    for d in range(5,2048,2):
        if d==83 or d in FIXED or d%31==0 or d%61==0:
            continue
        assert check_case(binary,5,d,FIXED,min_a=7),(d,'small d')
        count+=1
    print('Closed',count,'small d graphs plus the independent p=83 obstruction.',flush=True)
    for q,g in ((5,4),(7,4),(11,6),(13,6),(19,7)):
        check_gap(binary,(q,),5,g,29,14)
    for cap,g in ((2,7),(3,27),(4,30)):
        check_gap(binary,(),cap,g,g+23,g+4)
    for absent in ((23,),(37,43)):
        check_gap(binary,absent,4,11,50,40)
    print('Forced 5,7,11,13,19,23 and at least one of 37,43. Verified all birth caps.',flush=True)


def rows(binary):
    for k,p in sorted(set(LOW_SEEDS.items())|HIGH_SEEDS):
        certify_prime(p)
        assert pow(2,1<<k,p)==p-1
        candidates=routes(p)
        for e,d,path in candidates:
            assert d>3,(k,p,e,path)
            assert check_case(binary,5,d,FIXED,extra=(path,),min_a=7),(k,p,d,e,path)
        print(f'k={k}, p={p}, {len(candidates)} terminal cases excluded.',flush=True)


def cover(exe,bound,first,last):
    data=check_output([exe,str(bound),str(first),str(last)],text=True)
    return {tuple(map(int,line.split())) for line in data.splitlines()}


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--mode',choices=('complete','graphs','covers'),default='complete')
    mode=parser.parse_args().mode
    base=Path(__file__).resolve().parent
    with TemporaryDirectory() as temp:
        def build(name):
            out=Path(temp)/name
            run(['g++','-std=c++17','-O3','-Wall','-Wextra',str(base/(name+'.cpp')),'-o',out],check=True)
            return out
        if mode!='graphs':
            small=5000000
            direct={(k,p) for k in range(2,22)
                    for p in range(1+(1<<(k+2)),small,1<<(k+2))
                    if p%3==2 and pow(2,1<<k,p)==p-1}
            for name in ('fermat_seed_divisors','fermat_seed_crosscheck'):
                exe=build(name)
                assert cover(exe,small,2,21)==direct
                assert cover(exe,2*LIMIT,14,44)==HIGH_SEEDS
                print(name,'verified the six high Fermat pairs.',flush=True)
        if mode!='covers':
            binary=build('missing_three_graph')
            rows(binary)
            low_bounds(binary)
    print('Verified',mode,flush=True)


if __name__=='__main__':
    assert __debug__
    main()
