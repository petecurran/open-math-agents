"""Verify the global list when all prime divisors of d are Mersenne primes."""
from argparse import ArgumentParser
from math import gcd, isqrt
from pathlib import Path

from five_even_case import certify_prime
from large_three_registers import HEIGHTS, closes
from mersenne_terminal_choices import branches, route
from small_missing_census import gate
from smooth_ternary_scan import GATES, SMOOTH, gated, values


def mersenne_list():
    actual=[]
    for b in range(2,76):
        if any(b%l==0 for l in range(2,isqrt(b)+1)):
            continue
        q=(1<<b)-1
        if q in SMOOTH:
            certify_prime(q)
            actual.append(q)
        else:
            # A nonunit witness or a failed Fermat congruence proves compositeness.
            assert any(gcd(q,w)>1 or pow(w,q-1,q)!=1 for w in range(2,100)),b
    assert actual==SMOOTH


def gate_rows(binary):
    for p,(absent,present) in GATES.items():
        ha = 18 if p in (7,31) else 80
        hp = 18 if p==7 else 65 if p==31 else 80
        gate(binary,p,False,ha,absent)
        gate(binary,p,True,hp,present)


def replay(binary):
    mersenne_list()
    gate_rows(binary)
    numbers=list(values())
    assert len(numbers)+2==48390 and len({d for d,_ in numbers})==len(numbers)
    todo=sorted(gated())
    assert len(todo)==973
    surviving={}
    for d,single,multiple in todo:
        for m,paths,cap,absent in branches(d,75,HEIGHTS):
            if (m==1 and not single) or (m!=1 and not multiple):
                continue
            if not closes(binary,d,paths,cap,HEIGHTS,absent):
                surviving.setdefault(d,[]).append(m)
    assert surviving=={d:['tail'] for d in (10287,277749,1572861,6145149)},surviving
    assert 6145149==3*127**3 and (127+1)*6145149 < 1 << max(HEIGHTS)
    assert 277749==3**7*127 and 555497==67*8291 and gcd(67,8291)==1
    certify_prime(761)
    certify_prime(6857)
    assert pow(2,857,6857)==1 and pow(2,380,761)==1 and 380%8
    print('Checked 48390 smooth numbers, 973 gated candidates and all multiplicities.',flush=True)
    # With m>1 beyond the cutoff, m is an odd prime. Test small m which
    # could have passed the cutoff but precede the separate exponent sieve.
    for d,p in ((31,31),(381,127),(3429,127),(277749,127)):
        for m in range(2,65):
            if p**m < 1<<max(HEIGHTS) or any(m%l==0 for l in range(2,isqrt(m)+1)):
                continue
            assert route(p,m,d) is None,(d,m)
    print('Every mixed survivor requires a prime exponent outside the small window.',flush=True)


if __name__=='__main__':
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('binary',type=Path)
    args=ap.parse_args()
    assert __debug__
    replay(args.binary.resolve())
