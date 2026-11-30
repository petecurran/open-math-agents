"""Replay the factor cover and all remaining graphs for v3(n)=5."""
from argparse import ArgumentParser
from itertools import combinations
from math import gcd, prod
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from five_candidate_registers import enumerate_cases, verify
from five_register_factors import INTERNAL, LIMIT, MERSENNE, ordinary, prime, small_high_powers


def factored_routes():
    """A second root search, using exact factor products instead of root tests."""
    paths={1:(),3:()}
    frontier=list(paths)
    out={}
    while frontier:
        possible={}
        for x in frontier:
            for j in range(1,62):
                q=(x<<j)-1
                if q>=LIMIT*LIMIT:
                    break
                if q<=3 or q%3==0 or (x==5 and q!=19) or (x==7 and q!=13):
                    continue
                assert q not in possible
                possible[q]=x
        if not possible:
            break
        values='\n'.join(map(str,possible))+'\n'
        data=run(['factor'],input=values,capture_output=True,text=True,check=True).stdout
        frontier=[]
        pending=set(possible)
        for line in data.splitlines():
            head,tail=line.split(':')
            q=int(head)
            pending.remove(q)
            factors=list(map(int,tail.split()))
            assert factors and min(factors)>1 and prod(factors)==q
            p=factors[0]
            if any(l!=p for l in factors):
                assert any(gcd(a,b)==1 for a,b in combinations(factors,2))
                continue
            if p in (3,31,61) or (len(factors)>1 and p in (5,7,11,13,19,23)):
                continue
            path=(*paths[possible[q]],q)
            paths[q]=path
            frontier.append(q)
            if len(factors)<=2 and p<LIMIT and p not in INTERNAL and prime(p):
                # On these actual full-prime endpoints two powers of the same
                # base cannot share the path.
                if all(v%p for v in path[:-1]):
                    out.setdefault(p,set()).add((len(factors),path))
        assert not pending
    return out


def verify_pool():
    assert small_high_powers()==[]
    expected=tuple(p for i in range(2,31) if (p:=(1<<i)-1) not in INTERNAL|{3} and prime(p))
    assert expected==MERSENNE
    bases={p:set(rows) for p,rows in ordinary().items()}
    assert len(bases)==119
    separate=factored_routes()
    # Filter ordinary paths with a repeated internal base using the exact
    # coprimality of their full-component values.
    separate={p:{(e,path) for e,path in rows if all(gcd(x,y)==1 for x,y in combinations(path,2))}
              for p,rows in separate.items()}
    assert {p:v for p,v in separate.items() if v}==bases
    print('All 119 ordinary base lists agreed. No higher exponent survived at a small non-Mersenne base.',flush=True)
    # A second smooth-number enumeration, multiplying each prime into an
    # existing table instead of recursively growing the selected tuple.
    products={1}
    for p in sorted(set(bases)|set(MERSENNE)|{3},reverse=True):
        cap=1 if p==3 else 30 if p in MERSENNE else max(e for e,path in bases[p])
        current=list(products)
        for _ in range(cap):
            current=[d*p for d in current if d*p<LIMIT]
            products.update(current)
    from five_candidate_registers import smooth_choices
    assert {d for d in products if d>2048 and (d%3!=0 or d<2**27)}=={d for d,fac in smooth_choices(bases)}
    print('Both multiplicative enumerations agree on all possible missing values before terminal-path compatibility.',flush=True)


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--mode',choices=('complete','pool','sieves','graphs'),default='complete')
    mode=parser.parse_args().mode
    base=Path(__file__).resolve().parent
    with TemporaryDirectory() as temp:
        def build(name,standard):
            out=Path(temp)/name
            run(['g++',f'-std=c++{standard}','-O3','-Wall','-Wextra',str(base/(name+'.cpp')),'-o',out],check=True)
            return out
        if mode in ('complete','pool'):
            verify_pool()
        if mode in ('complete','sieves'):
            for name in ('five_large_factor_sieve','five_large_factor_crosscheck'):
                exe=build(name,20)
                result=run([exe,'32769',str(LIMIT)],capture_output=True,text=True,check=True)
                print(name,result.stderr.strip(),flush=True)
                assert result.stdout=='' and '54396514' in result.stderr and 'unresolved 0' in result.stderr
        if mode in ('complete','graphs'):
            verify(build('missing_three_graph',17))
    print('Verified',mode,flush=True)


if __name__=='__main__':
    assert __debug__
    main()
