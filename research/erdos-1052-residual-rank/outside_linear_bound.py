"""Classify unitary perfect n with every odd prime outside 2^a+1 at most 3a."""

from argparse import ArgumentParser
from fractions import Fraction
from math import isqrt, prod
from pathlib import Path
import json

from check_ternary_closure import certify_primes
from outside_seed_census import weight

BITS = 23
TRIAL_BITS = 16
WHEEL = (3,5,7,11,13,17,19,23,29,31,37,41)
LAYERS = 10


def sieve(n):
    flags = bytearray([1])*(n+1)
    flags[0:2] = bytes(2)
    for p in range(2,isqrt(n)+1):
        if flags[p]:
            flags[p*p::p] = bytes((n-p*p)//p+1)
    return flags


def large_exponents():
    first = ((1<<BITS)+1)//3  # ceil((2^BITS-1)/3)
    assert 3*(first-1)+1 < 1<<BITS <= 3*first+1
    density = prod(Fraction(p-1,p) for p in WHEEL)
    slope = density+Fraction(1,1<<LAYERS)
    error = LAYERS*(1<<len(WHEEL))+sum(map(weight,WHEEL))
    coefficient = 3*slope+Fraction(2,BITS)
    assert coefficient < 1
    assert coefficient*first + slope+error < first+1
    return first


def refine(a, trial, witnesses):
    x = 3*a
    remaining = (1<<a)+1
    used = 0
    for p in (*trial,*witnesses):
        if remaining%p:
            if p in witnesses:
                raise ValueError(f'Invalid witness at exponent {a}')
            continue
        while remaining%p == 0:
            remaining //= p
        if p>x:
            used += weight(p)
    maximum = 1 if a%2 == 0 else 2
    return used + maximum*((remaining.bit_length()-1)//TRIAL_BITS)


def main(path,gp):
    first = large_exponents()
    flags = sieve(3*first)
    trial = tuple(p for p in range(3,1<<TRIAL_BITS,2) if flags[p])
    rows = {int(a):tuple(values) for a,values in json.loads(path.read_text()).items()}
    extra = {p for values in rows.values() for p in values}
    assert all(len(set(ps))==len(ps) and all(p>1<<TRIAL_BITS for p in ps)
               for ps in rows.values())
    certify_primes(extra,gp)
    print('Certified extra seed primes',len(extra),flush=True)
    budget = tested = refined = 0
    needed = set()
    for a in range(1,first):
        x = 3*a
        budget += sum(weight(p) for p in range(x-2,x+1) if p%2 and flags[p])
        if x<=1499:
            continue
        tested += 1
        maximum = 1 if a%2 == 0 else 2
        coarse = maximum*(a//((x+1).bit_length()-1))
        if budget+coarse<a+1:
            continue
        refined += 1
        if budget+refine(a,trial,())<a+1:
            continue
        assert a in rows and budget+refine(a,trial,rows[a])<a+1, a
        needed.add(a)
    assert needed==rows.keys()
    # (n, v2(n), largest outside prime) from the existing absolute census.
    known = [(6,1,1),(60,2,3),(90,1,5),(87360,6,7),(146361946186458562560000,18,313)]
    solutions = [n for n,a,p in known if p<=3*a]
    assert solutions==[6,60,87360]
    print('First analytic exponent',first,'finite budgets checked',tested,
          'refined',refined,'extra witness rows',len(needed),'solutions',solutions)


if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('--gp',default='gp')
    parser.add_argument('--witnesses',type=Path,default=Path('outside-linear-seed-witnesses.json'))
    args=parser.parse_args()
    if not __debug__:
        raise ValueError('Run with assertions enabled.')
    main(args.witnesses,args.gp)
