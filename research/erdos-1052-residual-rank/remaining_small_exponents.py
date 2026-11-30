"""Complete the bounded 3-exponent alternatives with a two-register forest."""
from argparse import ArgumentParser
from fractions import Fraction
from math import isqrt
from pathlib import Path

from small_two_registers import W, check_case, excludes, first_stops, forest, log_interval, twos


def check_ordinary_path(binary, B, path, g, h, k):
    # A power of 2 above the cutoff is inert and coprime to every candidate.
    rows, lo, hi = forest(2**(h+1), (path,), h)
    allowance = Fraction(2*W, 2**g-2)
    lo -= allowance
    cap = B - int((path[0]+1) >> twos(path[0]+1) == 3)
    cost = sum(twos(q+1) for q in path)
    budget = sum(row[4] for row in rows)
    assert sum(row[3] for row in rows) + max(0,hi) < 2**126
    assert excludes(binary, rows, lo-Fraction(W, 2**k), hi, budget, cap, 0)
    for a in range(max(5, cost-1), k):
        seed_low, seed_high = log_interval(2**a)
        assert excludes(binary, rows, lo-seed_high, hi-seed_low, a+1-cost, cap, 0)
    print(f'B={B}, fixed path {path}, d < 2^{g}.', flush=True)


def exclude_61():
    p = 61
    order = next(i for i in range(1,p) if pow(2,i,p)==1)
    h = twos(p*p-1)
    assert (order,h) == (60,3)
    assert p**3 > (p+1)*p
    assert p**16 > p*(2**order)
    primes=[l for l in range(3,128,2) if all(l%i for i in range(2,isqrt(l)+1))]
    assert p**2 > 127*16
    for j in range(1,order-h+2):
        E = 2**j
        found = False
        for i in range(1,min(4,h+j-2)+1):
            for l in primes:
                residue=(pow(p,E,l*l)+(1<<i)-1)%(l*l)
                if residue and residue%l == 0:
                    found = True
                    break
            if found:
                break
        assert found,j
    print('Excluded D={3,61} by the full 61-component.',flush=True)


def verify(binary):
    cases = [(2,(5,9),7,27,13), (3,(7,27),6,26,12), (5,(31,61,243),44,64,50)]
    exclude_61()
    for B,path,g,h,k in cases:
        stops, root = first_stops(B)
        assert root == (path[0]+1)>>twos(path[0]+1)
        assert stops == [(path[i],path[i+1:]) for i in reversed(range(len(path)-1))]
        for d,tail in stops:
            if d!=61:
                assert check_case(binary,B,d,tail,min_a=5)
        check_ordinary_path(binary,B,path,g,h,k)
        if B<5:
            count=0
            for d in range(5,2**g,2):
                if any(d%q==0 for q in path[:-1]) or d in path:
                    continue
                assert check_case(binary,B,d,path,min_a=5),(B,d)
                count+=1
            print(f'B={B}, all {count} remaining missing values excluded.',flush=True)
    print('Only B=5 or odd primes above 2^60 remain beyond the first four.',flush=True)


if __name__ == '__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('binary',type=Path)
    assert __debug__
    verify(parser.parse_args().binary.resolve())
