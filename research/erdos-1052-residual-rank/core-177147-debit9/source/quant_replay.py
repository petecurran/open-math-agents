"""Independent exact replay for the 1024 small-component census."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod


@cache
def fac(n):
    out=[]
    p=2
    while p*p<=n:
        while n%p==0:
            out.append(p)
            n//=p
        p+=1
    return tuple(out+[n]) if n>1 else tuple(out)


def odd(n):
    return n//(n&-n)


def divisors(m):
    ds={1}
    for p in fac(m):
        ds|={d*p for d in ds}
    return sorted(ds-{1})


pp={q:[q**j for j in range(1,8) if q**j<1024]
    for q in range(3,1024,2) if fac(q)==(q,)}


def supports(S):
    yield S
    if len(S)<5:
        for q in pp:
            if q>S[-1] and any(all(r>=q or r in S for r in fac(odd(x+1))) for x in pp[q]):
                yield from supports(S+(q,))


@cache
def key(d):
    x=2*d-1
    ff=fac(x)
    p=ff[0]
    if ff[-1]!=p or p%4!=1:
        return 0,0
    # Test 2^(2^j * odd(p-1)) from j=0 until the first return to 1.
    j=0
    while pow(2,(2**j)*odd(p-1),p)!=1:
        j+=1
    return j,p


def check(S,X):
    N,C=prod(X),prod(odd(x+1) for x in X)
    if N%C:
        return
    M=N//C
    Q=prod(F(x+1,x) for x in X)
    if Q>=2:
        return
    yield Q
    ds=divisors(M)
    def visit(m,j,k,seen,v):
        for i in range(j,len(ds)):
            d=ds[i]
            if m%d:
                continue
            t,p=key(d)
            if t!=k or p in S or p in seen:
                continue
            w=v*F(2*d,2*d-1)
            if w<2:
                yield w
                yield from visit(m//d,i+1,k,seen|{p},w)
    for k in {key(d)[0] for d in ds}-{0,1}:
        seed=prod(p for p,t in [(5,2),(17,3),(257,4)] if p in S and t==k)
        if M%seed==0:
            yield from visit(M//seed,0,k,set(),Q)


def run():
    best={i:F(0) for i in range(2,6)}
    for S in supports((3,5)):
        options=[[x for x in pp[q] if set(fac(odd(x+1)))<=set(S)] for q in S]
        for X in product(*options):
            for w in check(S,X):
                best[len(S)]=max(best[len(S)],w)
    assert list(best.values())==[F(8,5),F(128,65),F(16384,8255),F(2048,1027)]
    A=prod(F(p,p-1) for p in [3,5,7,11,13])
    for a,J in [(10,1200),(12,900)]:
        correction=(1+F(1,2**a))*F(J,J-1)/(1-A/F(2*(J-1)))
        for h in (F(1280,643)*F(1025,1024),max(best.values())):
            assert h*correction<2
    print(best)


if __name__=='__main__':
    run()
