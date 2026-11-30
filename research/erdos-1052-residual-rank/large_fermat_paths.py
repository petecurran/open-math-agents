"""All allowed missing stops for a compulsory Fermat divisor at the 75-bit bound."""
from argparse import ArgumentParser
from math import gcd
from pathlib import Path

from five_even_case import LOW_SEEDS, certify_prime
from five_fermat_traces import TRIAL
from large_three_registers import closes
from missing_factor_paths import long_obstruction, predecessor, relaxed_base, twos


def exponents(p):
    e, out = 1, set()
    while p**e <= (p+1)*(1 << 75):
        out.add(e)
        e += 1
    cutoff = None
    for ell in TRIAL:
        if len({pow(2,i,ell) for i in range(ell-1)}) != ell-1:
            continue
        if pow(p,1 << twos(ell-1),ell) == 1:
            continue
        s = 2*(ell-1)
        j = max(1,twos(ell-1),s+2-twos(p*p-1))
        while (1 << j)*(p.bit_length()-1) < 75+s:
            j += 1
        cutoff = j if cutoff is None else min(cutoff,j)
    assert cutoff is not None
    return sorted(out | {1 << j for j in range(cutoff)})


def stops(p):
    for e in exponents(p):
        if e*(p.bit_length()-1) >= 235 and long_obstruction(p,e,75):
            continue
        if e*p.bit_length() > 20000:
            raise ValueError(('unresolved long checkpoint',p,e))
        path, seen = [p**e], {3,p}
        while True:
            x = predecessor(path[0])
            if x in (1,3):
                yield e,x,tuple(path)
                break
            if x < 1 << 75 and all(gcd(x,relaxed_base(q)) == 1 for q in path[:-1]):
                yield e,x,tuple(path)
            if any(x % l == 0 for l in seen):
                break
            base = relaxed_base(x)
            if not base:
                break
            seen.add(base)
            path.insert(0,x)


if __name__=='__main__':
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('--binary',type=Path)
    ap.add_argument('indices',type=int,nargs='*')
    args=ap.parse_args()
    for k in args.indices or sorted(LOW_SEEDS):
        p=LOW_SEEDS[k]
        certify_prime(p)
        assert pow(2,1 << k,p)==p-1
        options=list(stops(p))
        print('k',k,p,'rows',len(options),flush=True)
        for e,d,path in options:
            if d in (1,3):
                print('ordinary',p,e,d,path,flush=True)
            elif args.binary:
                if gcd(d,35)!=1:
                    continue
                if not closes(args.binary.resolve(),d,(path,)):
                    print('unresolved',k,p,e,d,path,flush=True)
            else:
                print('row',k,p,e,d,path,flush=True)
