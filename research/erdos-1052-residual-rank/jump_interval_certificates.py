"""Find and independently verify periodic blocks forbidden to bounded binary jumps."""
from math import gcd, lcm, isqrt


def sieve(n):
    spf=list(range(n+1))
    for p in range(2,isqrt(n)+1):
        if spf[p]==p:
            for j in range(p*p,n+1,p):
                if spf[j]==j:
                    spf[j]=p
    return spf


def witnesses(n=1000000,cut=10000):
    spf=sieve(n)
    rows=[[] for _ in range(cut+1)]
    for p in range(3,n+1,2):
        if spf[p]!=p:
            continue
        order=p-1
        co=p-1
        while co>1:
            q=spf[co]
            while co%q==0:
                co//=q
            while order%q==0 and pow(2,order//q,p)==1:
                order//=q
        if order%2==0:
            d=order//2
            for j in range(d,cut+1,order):
                rows[j].append((d,p))
    return rows


def combine(a,m,b,n):
    g=gcd(m,n)
    if (a-b)%g:
        return None
    delta=((b-a)//g)*pow(m//g,-1,n//g)%(n//g)
    return (a+m*delta)%(m//g*n),m//g*n


def find(k,rows):
    excluded=1
    for j in range(1,k+1):
        excluded=lcm(excluded,2**j-1)
    candidates={}
    for d,opts in enumerate(rows):
        if not d:
            continue
        eligible=[(h,p) for h,p in opts if excluded%p]
        if len(eligible)<k+1:
            continue
        period=1; chosen=[]
        for _ in range(k+1):
            h,p=min(eligible,key=lambda pair:(lcm(period,2*pair[0]),pair))
            period=lcm(period,2*h)
            chosen.append((h,p)); eligible.remove((h,p))
        candidates[(d%period,period)]=chosen
    # Prescribe the binary valuations of the offsets. Odd factors of the
    # component moduli may overlap when the two congruences are compatible.
    a=0;m=2**k.bit_length();proof=[]
    for i in range(1,k+1):
        fits=[]
        for (d,n),cert in candidates.items():
            z=combine(a,m,(d-i)%n,n)
            if z:
                fits.append((z[1],z[0],cert))
        if not fits:
            return None
        m,a,cert=min(fits)
        proof.append(cert)
    return m,a,proof


def verify(k,m,a,rows):
    assert 0<=a<m and len(rows)==k
    for i,row in enumerate(rows,1):
        assert len({p for _,p in row})==k+1
        for h,p in row:
            assert p>=3 and all(p%d for d in range(2,isqrt(p)+1))
            assert all((2**j-1)%p for j in range(1,k+1))
            assert m%(2*h)==0 and (a+i)%(2*h)==h and pow(2,h,p)==p-1


if __name__=='__main__':
    rows=witnesses()
    for k in range(2,9):
        ans=find(k,rows)
        if ans:
            verify(k,*ans)
        print(k,ans,flush=True)
