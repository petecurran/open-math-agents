"""Enumerate odd exact components in increasing numerical order at fixed v2."""
from array import array
from bisect import bisect_left, bisect_right
from collections import Counter
from functools import cache
from math import gcd, isqrt, prod
import argparse
from subprocess import check_output


@cache
def certify_prime(p):
    if p<=1000000:
        assert p>=2 and all(p%d for d in range(2,isqrt(p)+1))
        return
    factors=full_factors(p-1)
    assert any(pow(g,p-1,p)==1 and all(gcd(pow(g,(p-1)//q,p)-1,p)==1 for q,e in factors)
               for g in range(2,300))


@cache
def full_factors(n):
    value,tail=check_output(['factor',str(n)],text=True).split(':')
    fs=Counter(map(int,tail.split()))
    assert int(value)==n and prod(p**e for p,e in fs.items())==n
    for p in fs:
        certify_prime(p)
    return tuple(sorted(fs.items()))



class PrimePowers:
    def __init__(self, limit, minimum=1):
        self.limit=limit
        max_base=limit if minimum==1 else isqrt(limit)
        sieve_end=max(10000,max_base+1)
        spf=array('I',range(sieve_end+1))
        for p in range(2,isqrt(sieve_end)+1):
            if spf[p]!=p:
                continue
            for j in range(p*p,sieve_end+1,p):
                if spf[j]==j:
                    spf[j]=p
        self.spf=spf
        rows=[]
        for p in range(3,max_base+1,2):
            if spf[p]!=p:
                continue
            e=minimum
            q=p**e
            while q<=limit:
                rows.append((q,p,e))
                e+=1
                q*=p
        self.rows=sorted(rows)
        self.values=[q for q,p,e in self.rows]

    @cache
    def factors(self,n):
        if n>=len(self.spf):
            return full_factors(n)
        fs=[]
        while n>1:
            p=self.spf[n]
            e=0
            while n%p==0:
                n//=p
                e+=1
            fs.append((p,e))
        return tuple(fs)


def smooth_products(primes,caps,upper):
    def generate(i,value):
        if i==len(primes):
            yield value
            return
        p=primes[i]
        cap=caps.get(p)
        h=0
        while value<=upper and (cap is None or h<=cap):
            yield from generate(i+1,value)
            value*=p
            h+=1
    yield from generate(0,1)


def search(a,table,initial,minimum,*,exponent_floors=None,initial_least=3,report_open=None):
    binary=2**a
    floors=exponent_floors or {}
    counts=Counter()
    hits=[]
    examples=[]
    demand=Counter(dict(table.factors(binary+1)))
    for p,e in initial.items():
        demand.update(dict(table.factors(p**e+1)))
    fixed_num=(binary+1)*prod(p**e+1 for p,e in initial.items())
    fixed_den=binary*prod(p**e for p,e in initial.items())

    def visit(fixed,demand,num,den,least):
        counts['visited']+=1
        if num>2*den or any(demand[p]>e for p,e in fixed.items()):
            return
        remaining=a+1-demand[2]
        required=set(demand)-set(fixed)-{2}
        slots=remaining-len(required)
        if slots<0:
            return
        if num==2*den:
            if not required:
                hits.append((a,tuple(sorted(fixed.items()))))
            return
        if remaining==0 or not required:
            return
        if remaining<=2:
            common=gcd(2*den,num)
            A,B=2*den//common,num//common
            difference=A-B
            exponents={2:remaining}
            exponents.update((p,e-demand[p]) for p,e in fixed.items())
            exponents.update((p,demand[p]) for p in required)
            assert prod(p**e for p,e in exponents.items())==A*B
            if remaining==1 or prod(e+1 for e in exponents.values())<=300000:
                def finish(values):
                    if min(values)<least or prod(values)%B:
                        return
                    new=dict(fixed)
                    for q in values:
                        fs=table.factors(q)
                        if len(fs)!=1:
                            return
                        p,e=fs[0]
                        if p in new or e<max(minimum,floors.get(p,0)):
                            return
                        new[p]=e
                    assert (2**a+1)*prod(p**e+1 for p,e in new.items())==2**(a+1)*prod(p**e for p,e in new.items())
                    hits.append((a,tuple(sorted(new.items()))))
                if B%difference==0:
                    finish([B//difference])
                if remaining==2:
                    for u in smooth_products(sorted(exponents,reverse=True),exponents,isqrt(A*B)):
                        v=A*B//u
                        if (u+B)%difference==0 and (v+B)%difference==0:
                            finish([(u+B)//difference,(v+B)//difference])
                counts['last_pairs']+=1
                return
        gap=2*den-num
        least=max(least,(num+gap-1)//gap)
        maxq=2*den*remaining//gap
        if least>maxq:
            return
        exhausted=prod(p for p,e in fixed.items() if demand[p]==e)

        def least_required(p,start):
            q=p**max(minimum,demand[p],floors.get(p,0))
            while q<start or gcd(q+1,exhausted)>1:
                q*=p
            return q

        # Lack of enough reciprocal contribution excludes all possible completions.
        def enough_mass(cutoff):
            allowance=slots*((10**24+cutoff-1)//cutoff)
            for p in required:
                q=least_required(p,cutoff)
                allowance+=(10**24+q-1)//q
            return 2*den*allowance>=gap*10**24

        if not enough_mass(least):
            return
        if slots>1 and maxq-least>8000 and not enough_mass(maxq):
            lo,hi=least,maxq
            while lo+1<hi:
                mid=(lo+hi)//2
                if enough_mass(mid):
                    lo=mid
                else:
                    hi=mid
            maxq=lo
        known=set(fixed)|required

        def descend(q,p,e,factors):
            if p in fixed or e<max(minimum,demand[p],floors.get(p,0)) or num*(q+1)>2*den*q:
                return
            budget=remaining
            new=0
            for r,v in factors:
                if r==2:
                    budget-=v
                elif r in fixed and v+demand[r]>fixed[r]:
                    return
                elif r not in known:
                    new+=1
            if budget < len(required)-(p in required)+new:
                return
            nd=demand.copy()
            nd.update(dict(factors))
            visit(fixed|{p:e},nd,num*(q+1),den*q,q+1)

        if slots>1:
            end=bisect_right(table.values,maxq)
            for i in range(bisect_left(table.values,least),end):
                q,p,e=table.rows[i]
                increment=q+1
                if (increment & -increment) > (1 << (slots+(p in required))):
                    continue
                if p not in fixed and e>=max(minimum,demand[p]) and gcd(increment,exhausted)==1:
                    descend(q,p,e,table.factors(q+1))
        # If slots vanish all remaining bases are known, including those above the table.
        start=least if slots<=1 else max(least,table.limit+1)
        if start<=maxq:
            for p in required:
                e=max(minimum,demand[p],floors.get(p,0))
                q=p**e
                while q<start:
                    e+=1
                    q*=p
                while q<=maxq:
                    if gcd(q+1,exhausted)==1:
                        descend(q,p,e,table.factors(q+1))
                    e+=1
                    q*=p
            if slots==1:
                bound=min(maxq,max(10**24,table.limit))
                caps={r:e-demand[r] for r,e in fixed.items()}
                smooth_bases=sorted((r for r in known if caps.get(r)!=0),reverse=True)
                for d in smooth_products(smooth_bases,caps,(bound+1)//2):
                    q=2*d-1
                    if q<start:
                        continue
                    fs=table.factors(q)
                    if len(fs)==1:
                        p,e=fs[0]
                        if p not in known and e>=minimum:
                            descend(q,p,e,table.factors(q+1))
                start=max(start,bound+1)
            if slots and start<=maxq:
                # Record uncovered optional bases beyond the table only if their
                # maximal mass, plus the required bases, might bridge the gap.
                tail=slots*((10**24+start-1)//start)
                for p in required:
                    q=least_required(p,start)
                    tail+=(10**24+q-1)//q
                if 2*den*tail>=gap*10**24:
                    counts['open']+=1
                    if report_open:
                        report_open(fixed,slots,start,maxq)
                    if len(examples)<3:
                        examples.append((tuple(sorted(fixed.items())),slots,start,maxq))

    visit(initial,demand,fixed_num,fixed_den,initial_least)
    return counts,hits,examples


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--limit',type=int,default=100000)
    parser.add_argument('--four-simple',action='store_true')
    parser.add_argument('--check-known',action='store_true')
    parser.add_argument('exponents',nargs='+',type=int)
    args=parser.parse_args()
    if not __debug__ or args.limit<10 or min(args.exponents)<1:
        raise ValueError('Enable assertions and use a positive binary exponent and table limit.')
    table=PrimePowers(args.limit,2 if args.four_simple else 1)
    init={3:1,5:1,7:1,13:1,11:2} if args.four_simple else {}
    for a in args.exponents:
        cc,hits,ex=search(a,table,init,2 if args.four_simple else 1)
        print(a,dict(cc),'solutions',hits,'open example',ex[:1],flush=True)
        if args.check_known:
            known=(6,60,90,87360,146361946186458562560000)
            want={n for n in known if (n & -n)==2**a}
            if args.four_simple:
                want={n for n in want if all(n%(p**e)==0 and n%(p**(e+1))!=0 for p,e in init.items())}
            got={2**k*prod(p**e for p,e in fs) for k,fs in hits}
            assert cc['open']==0 and got==want,(a,cc,got,want)
