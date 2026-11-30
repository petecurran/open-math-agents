"""Possible terminal paths for Fermat divisors in the B=5 alternative."""
from math import isqrt

from small_two_registers import relaxed_base, twos

LIMIT = 2**44
FIXED = (31,61,243)
TRIAL = tuple(p for p in range(3,252,2) if all(p%i for i in range(2,isqrt(p)+1)))


def exponents(p):
    assert p>3 and (p+1)&p  # non-Mersenne
    # A non-dyadic E gives p^E < (p+1)K.
    values={1}
    e=2
    while p**e <= (p+1)*LIMIT:
        values.add(e)
        e+=1
    ell=next(l for l in TRIAL if len({pow(2,i,l) for i in range(l-1)})==l-1
             and pow(p,1<<twos(l-1),l)!=1)
    steps=2*(ell-1)
    j=max(twos(ell-1),steps+2-twos(p*p-1),1)
    while (1<<j)*(p.bit_length()-1) <= steps+44:
        j+=1
    # At and beyond this index the two ell-collisions occur above the limit.
    assert twos(p*p-1)+j-1>steps and (1<<j)*(p.bit_length()-1)>steps+44
    values.update(1<<i for i in range(1,j))
    return sorted(values)


def large_collision(p,e):
    width=256
    assert e*(p.bit_length()-1)>44+width
    mod=1<<width
    low=pow(p,e,mod)
    residues={l:pow(p,e,l*l) for l in set(TRIAL)|{p,31,61}}
    shift=offset=0
    used={p,3,31,61}
    while True:
        offset+=1<<shift
        x=(low+offset)%mod
        if x==0:
            return False
        shift=twos(x)
        hits=[l for l,r in residues.items() if (r+offset)%l==0]
        if len(hits)>1 or any(l in used or (residues[l]+offset)%(l*l) for l in hits):
            return True
        used.update(hits)


def routes(p):
    out=[]
    for e in exponents(p):
        if e*(p.bit_length()-1)>300:
            assert large_collision(p,e),(p,e)
            continue
        path=[p**e]
        bases={p,3,31,61}
        while True:
            x=path[0]+1
            x >>= twos(x)
            if x in (1,3):
                out.append((e,x,tuple(path)))
                break
            if x<LIMIT and x not in FIXED and x%31 and x%61 and all(x%relaxed_base(q) for q in path[:-1]):
                out.append((e,x,tuple(path)))
            if any(x%l==0 for l in bases):
                break
            base=relaxed_base(x)
            if not base:
                break
            bases.add(base)
            path.insert(0,x)
    return out
