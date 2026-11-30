"""Exact search for all one-component odd splits of the five known unitary perfect integers."""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import gcd, prod

KNOWN = (6, 60, 90, 87360, 146361946186458562560000)


@cache
def factors(n):
    assert n > 0
    out = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            out.append(d)
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        out.append(n)
    return tuple(out)


def divisors_from_sources(target, sources):
    primes = {p for s in sources for p in factors(s)}
    remainder = target
    ds = [1]
    for p in sorted(primes):
        old = tuple(ds)
        power = 1
        while remainder % p == 0:
            remainder //= p
            power *= p
            ds.extend(d * power for d in old)
    assert remainder == 1
    return ds


def split_sets(component, cofactor, count):
    results = set()
    start = Fraction(component+1, component)

    def finish_pair(ratio, chosen, forbidden):
        num, den = ratio.as_integer_ratio()
        diff = num-den
        # (diff*z-den)(diff*w-den) = num*den.
        sources = (component, component+1, *chosen, *(z+1 for z in chosen))
        for u in divisors_from_sources(num*den, sources):
            v = num*den//u
            if u > v or (u+den)%diff or (v+den)%diff:
                continue
            z, w = (u+den)//diff, (v+den)//diff
            if z <= (chosen[-1] if chosen else component) or z%2 == 0 or w%2 == 0:
                continue
            if gcd(z, forbidden) > 1 or gcd(w, forbidden*z) > 1:
                continue
            fs = {k: factors(k) for k in (z,w)}
            if any(len(set(f)) != 1 for f in fs.values()):
                continue
            row = (*chosen,z,w)
            assert prod(Fraction(k+1,k) for k in row) == start
            results.add(row)

    def search(ratio, chosen, forbidden, left):
        if left == 2:
            finish_pair(ratio,chosen,forbidden)
            return
        num, den = ratio.as_integer_ratio()
        low = max((chosen[-1] if chosen else component)+1,den//(num-den)+1)
        z = low | 1
        while den*(z+1)**left >= num*z**left:
            if gcd(z,forbidden)==1 and len(set(factors(z)))==1:
                rest = ratio * Fraction(z,z+1)
                assert rest > 1
                search(rest,(*chosen,z),forbidden*z,left-1)
            z += 2

    search(start,(),cofactor,count)
    return sorted(results)


def verify():
    edges = []
    for n in KNOWN:
        for p, e in sorted(Counter(factors(n)).items()):
            if p == 2:
                continue
            x = p**e
            capacity = ((x+1) & -(x+1)).bit_length()-1
            for count in range(2,capacity+1):
                rows = split_sets(x,n//x,count)
                print(n,p,count,rows,flush=True)
                for xs in rows:
                    y = (n//x)*prod(xs)
                    edges.append((n,y))
    return edges


if __name__ == '__main__':
    assert split_sets(7,1,3) == [(9,49,125),(13,25,49)]
    assert split_sets(27,1,2) == [(41,81)]
    edges = verify()
    assert edges == [(6,90)]
    print('All odd splits:', edges)
