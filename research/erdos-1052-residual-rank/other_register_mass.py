"""Exact bounds after removing any register, with the ordinary child of 3 deleted."""
from argparse import ArgumentParser
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import gcd
from pathlib import Path

from all_three_mass import certify, ln2, log_interval
from missing_three_graph import W, minimal_base, possible_prime


@cache
def relaxed_base(x):
    if possible_prime(x):
        return x
    base = minimal_base(x)
    return base if base != x else None


def forest(d, h, full_three, multiplicity_floor=1):
    cutoff = 2**h
    parent, base, root = {}, {}, {}
    pending = [1,d]
    while pending:
        x = pending.pop()
        y = 2*x-1
        while y < cutoff:
            # In the full-3 case its actual child and every descendant of
            # that child are charged to the removed product.
            allowed = not full_three or (y % 3 and (y % 3 == 1 or (x == d and d % 3 == 0)))
            if y > 3 and y != d and allowed:
                p = relaxed_base(y)
                if p is not None and (d != 5 or p != 5 or y >= 5**multiplicity_floor):
                    parent[y], base[y] = x,p
                    root[y] = y if x in (1,d) else root[x]
                    if gcd(p,d) == 1:
                        pending.append(y)
            y = 2*y+1
    return parent,base,root


def exclude(binary, d, h, k, full_three, floor=1, birth_cap=None):
    parent,base,root = forest(d,h,full_three,floor)
    order = sorted(parent)
    births = sum(parent[y] in (1,d) for y in order)
    at_d = [y for y in order if parent[y] == d]
    subsets = [at_d] if birth_cap is None else combinations(at_d,min(len(at_d),birth_cap))
    lo,hi = ln2()
    if full_three:
        lower_factor,upper_factor = log_interval(3)
        lo -= upper_factor
        hi -= lower_factor
    tail = F(2*births+8,2**h-1)
    lo -= (tail+F(2,2**k-2)+F(1,2**k))*W
    count = 0
    for subset in subsets:
        omitted = set(at_d).difference(subset)
        nodes = [y for y in order if root[y] not in omitted]
        ids = {y:i for i,y in enumerate(nodes)}
        groups = {p:i for i,p in enumerate(sorted({base[y] for y in nodes}))}
        rows = [(ids.get(parent[y],-1),groups[base[y]],*log_interval(y)) for y in nodes]
        certify(binary,rows,lo,hi)
        count += 1
    return count


def check(binary):
    # No exact 3. The all-register mass theorem already handles d >= 9.
    for d in (5,7):
        assert exclude(binary,d,12,6,False) == 1
    assert F(1,8)-F(1,9)>F(1,2**15)
    assert 2*((2**5+1)*7**3+1) < 2**15
    # Exact 3, frozen after its own single factor. d=5 needs multiplicity
    # split because at least three births prohibit the component 25.
    count = 0
    for d in range(5,89,2):
        if d % 9 == 0:
            continue
        if d == 5:
            for floor,cap in ((1,1),(2,2),(3,None)):
                count += exclude(binary,d,34,23,True,floor,cap)
        else:
            count += exclude(binary,d,20,12,True)
    # Large d and sufficiently large a.
    assert F(64,33)/((1-F(2,89))*(1-F(2,2**23))) < F(2**13,2**12+1)
    # Remaining small a, subdivided at d=8192 to bound the denominator.
    assert F(1,2*(2**11+2))-F(1,8192) > F(1,2**65)
    assert 2*((2**11+1)*8192**4+1) < 2**65
    assert 2*((2**22+1)*87**6+1) < 2**65
    print('Two no-full-3 graphs and',count,'full-3 graph subsets passed.')


if __name__ == '__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('binary',type=Path)
    assert __debug__
    check(parser.parse_args().binary.resolve())
