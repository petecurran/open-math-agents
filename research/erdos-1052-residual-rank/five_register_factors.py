"""Terminal factors of the remaining missing predecessor in the B=5 case."""
from functools import cache
from math import isqrt

from five_fermat_traces import FIXED, exponents, large_collision
from small_two_registers import relaxed_base, twos


LIMIT=2**30
SIMPLE={5,7,11,13,19,23,31,61}
INTERNAL={5,7,31,61}
MERSENNE=(127,8191,131071,524287)
REQUIRED_CHILD={5:19,7:13}


@cache
def prime(p):
    return p>=2 and all(p%i for i in range(2,isqrt(p)+1))


def ordinary():
    parents={}
    roots=[1,3]
    while roots:
        x=roots.pop()
        q=2*x-1
        while q<LIMIT**2:
            if q>3 and q%3 and (x not in REQUIRED_CHILD or q==REQUIRED_CHILD[x]):
                p=relaxed_base(q)
                if p and p not in (3,31,61) and (p not in SIMPLE or p==q):
                    assert q not in parents
                    parents[q]=x
                    roots.append(q)
            q=2*q+1
    routes={}
    for q in parents:
        root=isqrt(q)
        if root*root==q and 3<root<LIMIT and prime(root):
            p,e=root,2
        elif q<LIMIT and prime(q):
            p,e=q,1
        else:
            continue
        if p in INTERNAL:
            continue
        path=[q]
        while parents[path[0]] not in (1,3):
            path.insert(0,parents[path[0]])
        bases=[relaxed_base(v) for v in path]
        if len(bases)==len(set(bases)):
            routes.setdefault(p,[]).append((e,tuple(path)))
    return routes


def possible_return(p,e):
    # Larger exponents are tested with residues and must exhibit an obstruction.
    if e*(p.bit_length()-1)>300:
        if large_collision(p,e):
            return []
        if e*p.bit_length()>20000:
            raise ValueError(('unresolved long exponent',p,e))
    current=p**e
    path=[current]
    seen={3,31,61,p}
    possible=[]
    while True:
        x=(current+1)>>twos(current+1)
        if x in (1,3):
            possible.append((x,tuple(path)))
            return possible
        if x%p==0 and 2048<x<LIMIT and all(x%l for l in INTERNAL):
            possible.append((x,tuple(path)))
        if any(x%l==0 for l in seen):
            return possible
        base=relaxed_base(x)
        if not base:
            return possible
        seen.add(base)
        path.insert(0,x)
        current=x


def small_high_powers():
    accepted=[]
    for p in range(5,32769,2):
        if p in INTERNAL or not (p&(p+1)) or not prime(p):
            continue
        for e in exponents(p):
            if e<4 or e&(e-1):
                continue
            for d,path in possible_return(p,e):
                accepted.append((p,e,d,path))
    return accepted


if __name__=='__main__':
    ordinary_routes=ordinary()
    print('ordinary prime bases',len(ordinary_routes),flush=True)
    print('square routes',[(p,path) for p,rows in ordinary_routes.items() for e,path in rows if e==2],flush=True)
    print('small higher-power returns',small_high_powers(),flush=True)
