"""Check the layer indices, the local child argument, and the resulting counts."""
from math import gcd, isqrt, prod
from subprocess import check_output

from five_even_case import certify_prime
from nine_seed_sieve import least_factors


def factor(n):
    head,row=check_output(['factor',str(n)],text=True).split(':')
    factors=list(map(int,row.split()))
    assert int(head)==n and prod(factors)==n
    for p in set(factors):
        certify_prime(p)
    return {p:factors.count(p) for p in sorted(set(factors))}


def val(n,p):
    assert n>0
    t=0
    while n%p==0:
        n//=p
        t+=1
    return t


def layers():
    count=0
    for u in (1,5,7,11,13):
        for i in range(1,6):
            b=3**(i-1)*u
            if not 3<=b<=75:
                continue
            x=2**b
            L=x*x-x+1
            assert (x+1)*L==x**3+1 and gcd(L,x+1)==3 and L%9==3 and (L//3)%8==3
            factors=factor(L//3)
            assert all(q%8 in (1,3) for q in factors)
            witnesses=[q for q,e in factors.items() if q%24==19 and e%2]
            assert witnesses
            for q in witnesses:
                assert pow(2,6*b,q)==1 and pow(2,2*b,q)!=1 and q>=2*3**i+1
                assert val(2**(9*b)+1,q)==factors[q]
            count+=1
    print('Verified',count,'complete ternary layers and their lifted seed valuations.',flush=True)


def local_children(limit):
    spf=least_factors(limit)
    count=0
    for r in range(3,limit+1,2):
        if spf[r]!=r:
            continue
        e=1
        z=r
        while z<=limit:
            shift=val(z+1,2)
            q=(z+1)>>shift
            if q%3==2:
                p=spf[q]
                if p**val(q,p)==q and r!=3:
                    assert e==1 and r%12==7 and shift%2==0,(q,r,e)
                    count+=1
            e+=1
            z*=r
    print('Checked',count,'local ordinary edges up to',limit,flush=True)


def examples():
    for n in (6,60,90,87360,146361946186458562560000):
        ex=factor(n)
        a=ex[2]
        odd={p:p**e for p,e in ex.items() if p!=2}
        assert prod(y+1 for y in [2**a,*odd.values()])==2*n
        missing={((y+1)>>val(y+1,2)) for y in odd.values()}-set(odd.values())-{1}
        bases=set().union(*(factor(d) for d in missing))
        predecessors=[(y+1)>>val(y+1,2) for y in odd.values()]
        terminals={p for p,y in odd.items() if y not in predecessors}
        seed=2**a+1
        seed_bases=set(factor(seed))
        assert prod(odd[p] for p in terminals)==seed*prod(d for d in predecessors if d in missing)
        assert terminals==seed_bases|bases
        assert len(terminals)==sum(d not in odd.values() for d in predecessors)
        if 3 in terminals:
            H=max((val(d,3) for d in missing),default=0)
            assert ex[3]<=(H+1)*len(seed_bases)+H*len(bases)+1
        C=sum(y%3==2 for y in odd.values())
        R=sum(ex[p]==1 and p%12==7 and val(p+1,2)%2==0 for p in odd)
        assert C<=R+sum(p%3==2 for p in bases)+(1+a%2)*sum(d%3==0 for d in missing)+2
        if a%2:
            s=val(a,3)
            M=sum(d%3==2 for d in missing)+sum(p%24==19 for p in bases)
            assert 2*s<=ex.get(3,0)+M and s<=min(R,C)+M+1
            h=max(0,s-1-C-sum(d%3==2 for d in missing))
            assert prod(missing)>=prod(2*3**i+1 for i in range(2,h+2))
    for h in range(1,32):
        assert prod(2*3**i+1 for i in range(2,h+2))>2**h*3**(h*(h+3)//2)
    assert 5**31>2**71 and 3**44 < 2**71 < 3**45
    assert 45*(25*10**15)+1529 < 2**60 and 44*34+33==1529
    assert 45*(25*10**15)+1981 < 2**60 and 44*45+1==1981
    print('Checked the five known examples and the 25 quadrillion threshold.',flush=True)


if __name__=='__main__':
    assert __debug__
    layers()
    local_children(1000000)
    examples()
