"""If all other missing-register mass is tiny, isolate children 5 and 11."""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
import subprocess

from all_three_mass import ln2, log_interval
from missing_three_graph import W
from other_register_mass import relaxed_base


def classify(binary,d,y,h,k,terminal=False,floor=1,cap=None,second=None,after_second=None,suffix=()):
    # d=0 retains just the ordinary forest. The virtual zero-weight node
    # gives the full y at most one child in every selection.
    fixed = (3,y) if second is None else (3,y,second)
    if after_second is not None:
        assert second is not None
        fixed = (*fixed,after_second)
    for q in suffix:
        shift, remainder = divmod(q+1, fixed[-1])
        assert remainder == 0 and shift >= 2 and shift & (shift-1) == 0
        fixed = (*fixed,q)
    endpoint = fixed[-1]
    fixed_bases = {relaxed_base(q) for q in fixed}
    assert None not in fixed_bases
    pending = [1] + ([d] if d else [])
    if not terminal and (not d or gcd(d,endpoint)==1):
        pending.append(endpoint)
    parent,base,root = {},{},{}
    while pending:
        x = pending.pop()
        q = 2*x-1
        while q < 2**h:
            if q > 3 and q % 3 == 1 and q != d:
                p = relaxed_base(q)
                if p and p not in fixed_bases and (not d or d % p or q >= p**floor):
                    parent[q],base[q] = x,p
                    root[q] = q if x in (1,d,endpoint) else root[x]
                    if not d or gcd(p,d)==1:
                        pending.append(q)
            q = 2*q+1
    order = sorted(parent)
    starts = [q for q in order if parent[q]==d]
    births = sum(parent[q] in (1,d,endpoint) for q in order)
    lo,hi = ln2()
    for x in fixed:
        lower,upper = log_interval(x)
        lo -= upper
        hi -= lower
    lo -= (F(2*births+12,2**h-1)+F(2,2**k-2)+F(1,2**k))*W
    cases = [starts] if cap is None else combinations(starts,min(len(starts),cap))
    for selected in cases:
        absent = set(starts).difference(selected)
        nodes = [q for q in order if root[q] not in absent]
        ids = {q:i+1 for i,q in enumerate(nodes)}
        groups = {p:i+1 for i,p in enumerate(sorted({base[q] for q in nodes}))}
        rows = [(-1,0,0,0)]
        for q in nodes:
            index = 0 if parent[q] == endpoint else ids.get(parent[q],-1)
            rows.append((index,groups[base[q]],*log_interval(q)))
        text = '\n'.join([str(len(rows)),*(' '.join(map(str,r)) for r in rows),
                          f'{lo.numerator//lo.denominator} {-(-hi.numerator//hi.denominator)}'])
        result = subprocess.run([str(binary)], input=text, text=True,capture_output=True)
        if result.returncode == 1 and result.stdout.startswith('unresolved '):
            return False
        if result.returncode or not result.stdout.startswith('excluded '):
            raise ValueError((d,y,h,k,result.stderr))
    return True


def verify(binary):
    children = []
    for j in range(1,24):
        y = 3*2**j-1
        if all(y % p for p in range(2,isqrt(y)+1)):
            children.append(y)
    assert children == [5,11,23,47,191,383,6143,786431]
    assert 3*2**23 > 2**24
    for y in children:
        # For 5 and 11 test terminality here; all larger y allow children.
        terminal = y <= 11
        cut = 10 if terminal else 7 if y==23 else 6
        assert classify(binary,0,y,cut+15,cut,terminal)
        largest = 2**cut+4
        assert F(1,largest)-F(1,2**207) > F(1,largest+1)
        valid = [d for d in range(5,largest+1,2) if d%3 and d!=y]
        pending = valid
        checks = ((22,14),(40,28),(68,50),(95,78)) if terminal else ((32,22),)
        for h,k in checks:
            pending = [d for d in pending if not classify(binary,d,y,h,k,terminal)]
        for d in pending:
            assert not terminal
            for floor,cap in ((1,1),(2,2),(3,None)):
                assert classify(binary,d,y,100,86,False,floor,cap),(d,y,floor)
        print(f'y={y}, terminal required={terminal}, {len(valid)} possible d tested.',flush=True)
    for y,k in ((5,31),(11,24)):
        assert classify(binary,0,y,k+15,k), y
        bound=2**k+4
        assert F(1,bound)-F(1,2**207)>F(1,bound+1)
    assert 13*14//2 > 86
    assert 2*((2**85+1)*1028**12+1) < 2**207


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('binary',type=Path)
    assert __debug__
    verify(parser.parse_args().binary.resolve())
