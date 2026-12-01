"""Restrict the four small odd components of a solution with twelve odd primes."""

from functools import cache
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
import json

from seed_prime_orders import primes

TRACKED=(3,5,7,11,13)
BINS=((0,0),(1,1),(2,2),(3,6),(7,0))
ORDINARY=tuple(p for p in primes(1300) if p not in TRACKED)


@cache
def ordinary(denominators, count=12, odd_simple=False):
    prices=tuple(F(d+1,d) if d else F(1) for d in denominators)
    weights=[]
    for p in ORDINARY:
        charge=prod(lam for q,lam in zip(TRACKED,prices) if (p+1)%q==0)
        simple = F(p+1,p)/charge
        if odd_simple and p % 9 in (5, 8):
            simple = F(1)
        weights.append(max(F(p*p+1,p*p),simple))
    weights.sort(reverse=True)
    assert weights[count-1]>F(1302,1301)
    return tuple(prod(weights[:k]) for k in range(count+1))


def bound(bins,denominators,count=12):
    odd_simple = count % 2 == 1 and bins[0] == (1,1)
    if odd_simple and any(p != 3 and lo and lo == hi and pow(p,lo,9) in (5,8)
                          for p,(lo,hi) in zip(TRACKED,bins)):
        return F(0)
    receipts=prod(q**lo+1 for q,(lo,hi) in zip(TRACKED,bins) if lo and lo==hi)
    binary_minimum = 1 << (count-1)
    total=F(binary_minimum+1,binary_minimum)
    for q,(lo,hi),d in zip(TRACKED,bins,denominators):
        paid=0
        while receipts%q==0:
            receipts//=q
            paid+=1
        if hi or not lo:
            if paid>hi:
                return F(0)
            if d:
                total*=F(d+1,d)**(hi-paid)
        else:
            assert d==0
        if lo:
            total*=F(q**lo+1,q**lo)
    return total*ordinary(tuple(denominators),count,odd_simple)[count-sum(lo>0 for lo,hi in bins)]


def classify(e):
    if e==3:
        prices=json.loads(Path('twelve-high-three-prices.json').read_text())
        prices=[([[3,0],*ranges],[0,*ds]) for ranges,ds in prices]
    else:
        prices=json.loads(Path(f'twelve-three-{e}-prices.json').read_text())
    rows={tuple(map(tuple,ranges)):tuple(ds) for ranges,ds in prices}
    initial=(3,0) if e==3 else (e,e)
    survived=[]
    excluded=impossible=0
    for shape in product(BINS,repeat=4):
        bins=(initial,*shape)
        if bins in rows:
            assert bound(bins,rows[bins])<2
            excluded+=1
        elif bound(bins,(0,)*5)==0:
            impossible+=1
        else:
            survived.append(bins)
    assert excluded==len(rows)
    print('Three exponent branch',e,'price exclusions',excluded,'incompatible',impossible,
          'remaining',len(survived),flush=True)
    return sorted(survived)


if __name__=='__main__':
    if not __debug__:
        raise ValueError('Use enabled assertions.')
    for e in (1,2):
        expected=sorted(tuple(map(tuple,row)) for row in json.loads(Path(f'twelve-three-{e}-viable.json').read_text()))
        assert classify(e)==expected
    high=classify(3)
    assert len(high)==5 and all(row[1]==row[2]==(1,1) for row in high)
    higher=[]
    for (_, *row) in high:
        # Only five cases remain; test this simple grid of valid multipliers.
        bins=((5,0),*row)
        denoms=[(0,) if lo and not hi else (0,5,10,25,70,200) for lo,hi in row]
        if all(bound(bins,(0,*ds))>=2 for ds in product(*denoms)):
            higher.append(bins)
    assert higher==[((5,0),(1,1),(1,1),(1,1),(1,1))]
    assert all(row[3]==(1,1) or row[4]==(1,1) for row in high)
    print('At exponent five or above all four other tracked primes must be simple.')
