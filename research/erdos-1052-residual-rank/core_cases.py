"""Complete all-exponent checks for the listed odd powerful parts."""
from collections import Counter
from math import prod
from core_frontier import fac, odd, run
from certified_factors import factor
from rank_classify import seeds

CORES=(9,25,27,49,81,121,125,169,225,289,343,361,441,529)
FINE_LIMITS=[23,63,127,511]+[2000*4**i for i in range(13)]


def fixed_seed(a,seed,c):
    powers={p:p**e for p,e in Counter(fac(c)).items()}
    used=Counter()
    simple=set()
    todo=list(powers.values())
    def add(factors):
        for p,e in factors.items():
            if p in powers:
                used[p]+=e
                if p**used[p]>powers[p]:
                    return False
            elif e!=1 or p in simple:
                return False
            else:
                simple.add(p)
                todo.append(p)
        return True
    if not add(seed):
        return None
    while todo:
        if not add(Counter(factor(odd(todo.pop()+1)))):
            return None
    if any(p**used[p]!=x for p,x in powers.items()):
        return None
    n=2**a*c*prod(simple)
    increments=(2**a+1)*prod(x+1 for x in powers.values())*prod(p+1 for p in simple)
    return n if increments==2*n else None


def verify():
    tables=seeds()|seeds(True)
    for c in CORES:
        limits=[23,63,127,511,2000]
        amin=40
        if c==25:
            amin=80
            for mode in [dict(seed_roots=(3,)),dict(three_root_order=3),dict(seed_debits=5)]:
                assert not run(c,FINE_LIMITS,amin=amin,focused=True,**mode)
        elif c==121:
            assert not run(c,limits,seed_roots=(3,))
            assert not run(c,limits+[8000,32000,128000,512000],three_root_order=2)
        else:
            assert not run(c,limits)
        answers=[n for a in range(1,amin) if (n:=fixed_seed(a,tables[a],c))]
        assert answers==([90] if c==9 else [])
        print('all exponents checked for odd powerful part',c,answers,flush=True)
    assert fixed_seed(18,tables[18],625)==146361946186458562560000


if __name__=='__main__':
    verify()
