"""Independently recheck the large-exponent residual intervals and missing primes."""
from functools import cache
from itertools import product
from math import gcd, prod
from ternary_three_crosscheck import (Q, admissible, independent_tail, prime_power, ratio,
                                      states, stripped_shift, weight)

SLACK=Q(100000,99999)
CORE=[(3,3),(5,5),(7,7)]

@cache
def pure(b,p):
    if p==2:
        return False
    z=4%p
    exponent=1
    while z!=1 and exponent<p:
        z=pow(z,b,p)
        exponent*=b
    return z==1


def harvest(b):
    # Each positive level uses its own cutoff and a test on the quotient
    # between consecutive levels. Only the candidates passing both modular
    # tests need a primality check. A different stopping rule bounds the tail.
    level=b
    known=set()
    upper=Q(0)
    while 2*level < 2**19:
        m=2*level
        for p in range(1+m,4096*m,m):
            if pow(2,m,p)==1 and pow(2,m//b,p)!=1 and prime_power(p)==(p,1):
                known.add(p)
        upper+=Q(1,4096*(12+m.bit_length()-1))
        level*=b
    u=(2*level).bit_length()-1
    upper+=Q(u+2,2**(u-1))
    upper+=sum((Q(1,p) for p in known if p>=1000),Q(0))
    return sorted(p for p in known if p<1000),upper


def checks_other():
    through=[p for p in range(5,512) if prime_power(p)==(p,1)]
    for b in through:
        head,tail=harvest(b)
        rows=[]
        for p in head:
            valid=[]
            for _,z,l,h in states(p):
                if z and p%3==2 and prime_power(z)[1]%2:
                    continue
                valid.append((p,z,l,h))
            rows.append(valid)
        for row in product(*rows):
            for x in (13,19):
                fixed=CORE+[(x,x)]+[(p,z) for p,z,_,_ in row if z]
                lo=prod(weight(z) for _,z in fixed)
                hi=lo*prod(h for _,z,_,h in row if not z)*SLACK/(1-tail)
                if lo>=2 or hi<ratio(12):
                    continue
                incoming=prod(z+1 for _,z in fixed)
                if any(incoming%(p*z)==0 for p,z in fixed):
                    continue
                # Remove the defined outside components to full capacity, then
                # remove all factors in the tower and every power of two.
                rest=incoming//gcd(incoming,5*7*x)
                while rest%2==0:
                    rest//=2
                for d in range(3,20002,2):
                    if rest%d==0 and prime_power(d)==(d,1) and pure(b,d):
                        while rest%d==0:
                            rest//=d
                assert rest>1, (b,x,row)
    print(f"Alternative layer estimates and product divisions passed for {len(through)} finite prime bases.")


def checks_three():
    independent_tail()
    head=(19,73,163,487,1459,2593)
    options=[]
    for x in range(8,220):
        pf=prime_power(x)
        if pf and pf[0]>7 and not admissible(pf[0]) and (pf[0]%3!=2 or pf[1]%2==0):
            options.append((x,pf[0]))
    for row in product(*(states(p) for p in head)):
        for x,px in options:
            fixed=CORE+[(px,x)]+[(p,z) for p,z,_,_ in row if z]
            lo=prod(weight(z) for _,z in fixed)
            hi=lo*prod(h for _,z,_,h in row if not z)*Q(3500,3499)*SLACK
            if lo>=2 or hi*weight(x)<ratio(12):
                continue
            received=prod(z+1 for _,z in fixed)
            if any(received%(p*z)==0 for p,z in fixed):
                continue
            outgoing=prod(stripped_shift(z) for _,z in fixed)
            residue=outgoing//gcd(outgoing,5*x)
            if residue>1 and not prime_power(residue):
                continue
            # At 12 the seed has no tower prime factors and is below 100000.
            seed=4097
            after=outgoing*seed
            need=after//gcd(after,5*x)
            if (lo<=ratio(12)<=hi*weight(max(x,need)) and
                not any(received*seed%(p*z)==0 for p,z in fixed) and received%8192):
                pp=prime_power(need)
                if pp and pp[0] not in (5,px):
                    q,e=pp
                    while q**e<x or (q%3==2 and e%2):e+=1
                    assert hi*weight(q**e)<ratio(12)
            if hi*weight(x)<ratio(14):
                continue
            assert hi<ratio(14)
            cap=hi/(ratio(14)-hi)
            assert cap<99999
            for y in range(x,int(cap)+1):
                if lo*weight(y)>=2 or hi*weight(y)<ratio(14):
                    continue
                pp=prime_power(y)
                if not pp:
                    continue
                q,e=pp
                if q in (5,px) or admissible(q) or (q%3==2 and e%2):
                    continue
                together=fixed+[(q,y)]
                new=received*(y+1)
                if any(new%(p*z)==0 for p,z in together):
                    continue
                assert (5*x*y)%(outgoing*stripped_shift(y)) != 0, (x,y,row)
    print("Alternative base-three enumeration passed at exponent 12 and all even exponents above it.")

if __name__=='__main__':
    checks_three()
    checks_other()
