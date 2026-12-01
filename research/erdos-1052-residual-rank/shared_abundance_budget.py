"""Replay exact simple-recipient and cofactor charge inequalities on every known example."""
from collections import Counter, defaultdict
from fractions import Fraction
from math import prod
from known_odd_splits import KNOWN, factors


def check(n):
    exponents = Counter(factors(n))
    full = {p: p**e for p,e in exponents.items()}
    suppliers = defaultdict(set)
    for p, x in full.items():
        for q in set(factors(x+1))-{2}:
            suppliers[q].add(p)
    simple = [p for p,e in exponents.items() if p != 2 and e == 1]
    mass = sum((Fraction(1, p) for p in simple), start=Fraction(0))
    assert 1+mass <= prod(Fraction(p+1,p) for p in simple) <= 2
    checks = 0
    for Y in (3, 5, 10, 20, 60, 180, 1000, 10000):
        large_cofactors = {}
        for p in simple:
            choices = sorted(q for q in factors(p+1) if q != 2 and len(suppliers[q]) == 1)
            if not choices or p < Y:
                continue
            q = choices[0]
            assert (p+1) % full[q] == 0
            if q*q <= Y or exponents[q] != 1:
                continue
            h = (p+1)//q
            while h%2 == 0:
                h //= 2
            assert q not in large_cofactors
            large_cofactors[q] = (h, Fraction(1, p+1))
        for k in (1,2,3,8,16,31):
            charge = sum((w for h,w in large_cofactors.values() if h>k), start=Fraction(0))
            assert k*charge <= mass
            checks += 1
    return checks


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    print('Exact finite cofactor charge budgets:',sum(check(n) for n in KNOWN),'over',len(KNOWN),'examples')
