"""Check the unrestricted reciprocal-mass obstruction after removing any three primes."""
from fractions import Fraction as Q
from math import prod

from dyadic_mass_after_three import main as check_dyadic
from prime_power_period import THREE_BOUND, certify_small_factors, sieve
from ternary_three import (CORE, FLOOR, HEAD, certify_tail, exclude_small, f, factor,
                           in_tower, obligations, overpaid, prime, smaller_exceptions,
                           target, tower_rows, unassigned_outside)

LIMIT = 100_000
SLACK = Q(LIMIT,LIMIT-1)


def force_core():
    # Beyond the dyadic case, the smallest outside bases depend on b.
    u5 = Q(1521005,10**6)
    u11 = Q(142,100)
    general = Q(139,100)
    def below(value,a):
        assert value*SLACK < target(a)
    below(THREE_BOUND*f(9)/f(3)*f(5)*f(11)*f(13),5)
    below(u5*f(9)/f(3)*f(5)*f(7)*f(11),5)
    below(u11*f(7)*f(11)*f(13),5)
    below(u5*f(121)/f(11)*f(7)*f(13)*f(17),5)
    below(u5*f(251**2)/f(251)*f(7)*f(13)*f(19),6)
    below(THREE_BOUND*f(19**2)/f(19)*f(11)*f(13)*f(23),5)
    below(THREE_BOUND*f(25)*f(13)*f(23),5)
    below(THREE_BOUND*f(25)*f(11)*f(23),6)
    below(THREE_BOUND*f(625)*f(11)*f(13),6)
    # In the putative 25,11,13 case, 73 cannot be simple: 37 divides its shift.
    assert 73+1==2*37 and in_tower(73) and not in_tower(37)
    below(THREE_BOUND*f(25)*f(11)*f(13)*f(73**2)/f(73),8)
    assert 2**6+1==5*13 and 25+1==2*13
    reduced5 = u5*f(121)/f(11)*f(251**2)/f(251)
    below(reduced5*f(5)*f(13)*f(17),6)
    below(general*f(5)*f(11)*f(13),6)
    below(THREE_BOUND*f(49)/f(7)*f(5)*f(13)*f(31),6)
    below(Q(1401,1000)*f(5)*f(7)*f(25),12)
    below(THREE_BOUND*f(5)*f(220)**2,12)


def base_three():
    assert certify_tail() < Q(1,3000)
    count=0
    largest_y=0
    for row in tower_rows():
        heads={p:e for p,(e,_,_) in zip(HEAD,row) if e}
        for p,e in smaller_exceptions():
            x=p**e
            fixed={**CORE,**heads,p:e}
            paid=obligations(fixed)
            assert max(q**h for q,h in fixed.items())+1 < LIMIT
            missing=unassigned_outside(fixed,paid)
            if overpaid(fixed,paid) or len(missing)>1:
                continue
            low=prod(f(q**h) for q,h in fixed.items())
            high=low*prod(hi for h,_,hi in row if not h)*Q(3000,2999)*SLACK
            if low>=2 or high*f(x)<target(12):
                continue
            # The exponent 12 has seed 4097. It only requires small prime receipts.
            assert 2**12+1 < LIMIT
            exclude_small(12,x,p,fixed,paid,low,high)
            if high*f(x)<target(14):
                continue
            assert high<target(14)
            cap=high/(target(14)-high)
            last=cap.numerator//cap.denominator
            largest_y=max(largest_y,last)
            assert last+1 < LIMIT
            for y in range(x,last+1):
                ff=factor(y)
                if len(ff)!=1:
                    continue
                q,h=next(iter(ff.items()))
                if q in fixed or in_tower(q) or (q%3==2 and h%2) or missing-{q}:
                    continue
                if low*f(y)>=2 or high*f(y)<target(14):
                    continue
                count+=1
                complete={**fixed,q:h}
                receipts=paid+factor(y+1)
                assert overpaid(complete,receipts) or unassigned_outside(complete,receipts)
    print(f"Base 3: largest upper bound on y was {largest_y}; "
          f"the shifted factors ruled out {count} overlapping intervals.")


def first_layer_tail(b,levels,threshold):
    found=set()
    cost=Q(0)
    for j in range(1,levels+1):
        m=2*b**j
        for q in range(1+m,m*8192,m):
            if pow(2,m,q)==1 and pow(2,m//b,q)!=1 and prime(q):
                found.add(q)
        cost+=Q(1,8192*(13+m.bit_length()-1))
    bits=(2*b**(levels+1)).bit_length()-1
    cost+=Q(bits+2,2**(bits-1))
    cost+=sum((Q(1,q) for q in found if q>=threshold),Q(0))
    return sorted(q for q in found if q<threshold),cost


def belongs_to(b,q):
    v=q-1
    while v%b==0:
        v//=b
    return pow(2,2*((q-1)//v),q)==1


def other_bases():
    from itertools import product
    primes=sieve(2**17)
    count=0
    for b in (q for q in primes if 5<=q<512):
        d=1
        while d*b<4096:
            d*=b
        all_head=[q for q in primes[1:] if pow(2,2*d,q)==1]
        certify_small_factors(2**(2*d)-1,all_head)
        head=[q for q in all_head if 3<q<1000]
        tail=Q(15,4096)+Q(2*d,17*2**17)+sum((Q(1,q) for q in all_head if q>=1000),Q(0))
        if b==5:
            small,tail=first_layer_tail(5,7,1000)
            assert small==head
        choices=[]
        for p in head:
            row=[]
            e=1
            while p**e<=FLOOR:
                if p%3!=2 or e%2==0:
                    row.append((p,e,f(p**e),f(p**e)))
                e+=1
            if p%3==2 and e%2:
                e+=1
            row.append((p,0,Q(1),f(p**e)))
            choices.append(row)
        for row in product(*choices):
            for x in (13,19):
                assert not belongs_to(b,x)
                fixed={**CORE,x:1,**{q:e for q,e,_,_ in row if e}}
                paid=obligations(fixed)
                assert max(q**e for q,e in fixed.items())+1 < LIMIT
                if overpaid(fixed,paid):
                    continue
                if any(q!=2 and q not in fixed and not belongs_to(b,q) for q in paid):
                    continue
                low=f(3)*f(5)*f(7)*f(x)*prod(l for _,_,l,_ in row)
                high=f(3)*f(5)*f(7)*f(x)*prod(h for _,_,_,h in row)*SLACK/(1-tail)
                assert low>=2 or high<target(12)
                count+=1
    # For b >= 512, the entire positive-level tower is sufficiently light.
    large=Q(1,511)+Q(9*512,2*511**2)
    assert f(3)*f(5)*f(7)*f(13)*SLACK/(1-large)<target(12)
    print(f"All b>=5 passed, including {count} explicit interval checks.")

if __name__=='__main__':
    check_dyadic()
    force_core()
    base_three()
    other_bases()
