"""Exact residual-rank classification by seed partition and ordered components."""
from ast import literal_eval
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import prod
from pathlib import Path
import re
from certified_factors import factor, proven_prime

ROOT=Path(__file__).resolve().parent


def seeds(odd_binary=False):
    data={}
    name='odd-seeds.txt' if odd_binary else 'even-seeds.txt'
    for line in (ROOT/name).read_text().splitlines():
        a,p,e=re.fullmatch(r'(\d+) (\[.*?\]) (\[.*?\])',line).groups()
        a=int(a)
        data[a]=dict(zip(literal_eval(p),literal_eval(e),strict=True))
        assert prod(q**v for q,v in data[a].items())==2**a+1
        assert all(proven_prime(q) and v>0 for q,v in data[a].items())
    assert set(data)==set(range(1,124,2) if odd_binary else range(2,141,2))
    return data


def ord2(n):
    return (n&-n).bit_length()-1


def partitions(a,seed,rank,bound,required=()):
    for h in range(min(rank,len(seed))+1):
        for selected in combinations(seed,h):
            J=set(selected)
            outside={p:p**e for p,e in seed.items() if p not in J}
            need=J|set(required)
            for x in outside.values():
                need.update(factor((x+1)//2**ord2(x+1)))
            if len(need)>rank or any(p in outside or (bound and p>bound) for p in need):
                continue
            vbudget=a+1-sum(ord2(x+1) for x in outside.values())
            if bound and vbudget>sum(ord2(p+1) for p in need)+(rank-len(need))*bound.bit_length():
                continue
            ratio=Q(2**(a+1),2**a+1)*prod(Q(x,x+1) for x in outside.values())
            yield outside,need,vbudget,ratio


@cache
def prime_power(x):
    if x<3 or x%2==0:
        return None
    ff=factor(x)
    return (ff[0],len(ff)) if ff[0]==ff[-1] else None


@cache
def divisors_of(n):
    ds=[1]
    for p,e in Counter(factor(n)).items():
        ds=[d*p**j for d in ds for j in range(e+1)]
    return tuple(ds)


def solve(a,seed,rank,bound,required,even_six=False):
    answers=set()
    nodes=0
    one_large=even_six and a>=16
    if even_six:
        small_pool=[p for p in range(3,256,2) if (not one_large or p!=5) and factor(p)==(p,)]
    for outside,initial,vbudget,ratio in partitions(a,seed,rank,bound,required):
        def search(row,need,v,remaining):
            nonlocal nodes
            nodes+=1
            last=row[-1][1] if row else 1
            used={p for p,x in row}
            slots=min(rank-len(row),v)
            if remaining==1 and not need and v==0:
                all_xs=list(outside.values())+[x for p,x in row]
                n=2**a*prod(all_xs)
                assert (2**a+1)*prod(x+1 for x in all_xs)==2*n
                answers.add(n)
            if remaining<=1 or slots<max(1,len(need)):
                return
            if even_six:
                if one_large:
                    known=need|used
                    big=sum(p>=40000 for p in known)
                    if 5 in known or big>1:
                        return
                    if (big or slots==len(need)) and v>sum(ord2(p+1) for p in need)+13*(slots-len(need)):
                        return
                others=[p for p in small_pool if p not in need and p not in outside and p not in used]
                assert len(others)>=slots-len(need)
                smallest=[max(last+1,p**(seed.get(p,0)+1)) for p in need]
                smallest.extend(max(last+1,p) for p in others[:slots-len(need)])
                if prod(Q(x+1,x) for x in smallest)<remaining:
                    return
            if bound and v>sum(ord2(p+1) for p in need)+(slots-len(need))*bound.bit_length():
                return
            P,Q0=remaining.numerator,remaining.denominator
            diff=P-Q0
            def admissible(x):
                w=prime_power(x)
                if not w:return None
                p,e=w
                if p in outside or p in used or (bound and p>bound) or e<=seed.get(p,0) or (one_large and p==5):
                    return None
                return p
            def finish(xs):
                if sum(ord2(x+1) for x in xs)!=v:
                    return
                pp=[admissible(x) for x in xs]
                if None in pp or len(set(pp))!=len(pp) or not need<=set(pp):
                    return
                if one_large and sum(p>=40000 for p in used|set(pp))>1:
                    return
                all_xs=list(outside.values())+[x for p,x in row]+list(xs)
                n=2**a*prod(all_xs)
                assert (2**a+1)*prod(x+1 for x in all_xs)==2*n
                answers.add(n)
            if Q0%diff==0 and Q0//diff>last:
                finish((Q0//diff,))
            if slots<2:
                return
            if slots==2:
                # (diff*x-Q0)(diff*y-Q0)=P*Q0 for two remaining components.
                if even_six:
                    low=max(last+1,Q0//diff+1)
                    high=2*P//diff
                    limit=(P*Q0+Q0)//diff
                    if high-low<=20000:
                        candidates=range(low if low%2 else low+1,high+1,2)
                    elif need or one_large:
                        # At least one of the two bases lies in this pool. It
                        # can be the larger component, so use the full limit.
                        bases=[min(need)] if need else [p for p in range(3,40000,2) if factor(p)==(p,)]
                        candidates=set()
                        for p in bases:
                            x=p**(seed.get(p,0)+1)
                            while x<=limit:
                                if x>=low:
                                    candidates.add(x)
                                x*=p
                    else:
                        candidates=None
                    if candidates is not None:
                        for x in candidates:
                            y,rem=divmod(Q0*(x+1),diff*x-Q0)
                            if not rem and y>last and y!=x and y%2:
                                finish((x,y))
                        return
                for d in divisors_of(P*Q0):
                    if d*d>=P*Q0 or (d+Q0)%diff:
                        continue
                    x=(d+Q0)//diff
                    if x<=last or x%2==0:
                        continue
                    z=P*Q0//d+Q0
                    if z%diff==0:
                        finish((x,z//diff))
                return
            high=slots*P//diff
            low=max(last+1,Q0//diff+1)
            if slots==len(need):
                options=set()
                for p in need:
                    x=p**(seed.get(p,0)+1)
                    while x<=high:
                        if x>=low:options.add(x)
                        x*=p
            elif bound and high>3*bound:
                options=set()
                for p in range(3,bound+1,2):
                    if factor(p)!=(p,):
                        continue
                    x=p**(seed.get(p,0)+1)
                    while x<=high:
                        if x>=low:options.add(x)
                        x*=p
            else:
                options=range(low if low%2 else low+1,high+1,2)
            for x in options:
                p=admissible(x)
                if p is None:
                    continue
                w=ord2(x+1)
                if w>=v:
                    continue
                mandatory=(need|set(factor((x+1)//(2**w))))-used-{p}
                if set(outside)&mandatory or (bound and any(q>bound for q in mandatory)):
                    continue
                search(row+((p,x),),mandatory,v-w,remaining*Q(x,x+1))
        search((),initial,vbudget,ratio)
    return nodes,sorted(answers)


if __name__=='__main__':
    ss=seeds()
    for r,restricted,cap,cut in [(5,(),19999,16),(6,(3,5),899,12)]:
        cases=[]
        result=set()
        for a,seed in ss.items():
            if a<cut or a+1<=r*cap.bit_length()+len(seed):
                options=list(partitions(a,seed,r,cap if a>=cut else None,restricted))
                if options:
                    cases.append((a,len(options),max(r-len(row[1]) for row in options)))
                    visits,found=solve(a,seed,r,cap if a>=cut else None,restricted)
                    result.update(found)
        assert result==({60,87360} if r==5 else set())
        print('rank',r,'candidate exponents',[a for a,h,d in cases],'solutions',sorted(result))
    assert solve(18,ss[18],8,313,(3,5))[1]==[146361946186458562560000]
    print('positive control recovered the fifth known unitary perfect number at residual rank eight')
    for rank,max_prime in [(5,249),(6,999)]:
        result=set()
        exponents=[]
        for a,seed in seeds(True).items():
            if a>=9 and a+1>rank*max_prime.bit_length()+2*len(seed):
                continue
            cap=max_prime if a>=9 else None
            if not list(partitions(a,seed,rank,cap)):
                continue
            exponents.append(a)
            result.update(solve(a,seed,rank,cap,())[1])
        assert result=={6,90}
        print('odd, rank',rank,'candidate exponents',exponents,'solutions',sorted(result))
