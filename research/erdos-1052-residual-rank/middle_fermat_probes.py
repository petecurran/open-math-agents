"""Test known Fermat divisors against the full terminal alternatives."""
from argparse import ArgumentParser
from math import gcd
from pathlib import Path

from five_even_case import certify_prime
from large_fermat_paths import stops
from large_three_registers import closes
from small_missing_census import SURVIVORS


SEEDS = {15:1214251009,16:825753601,17:31065037602817,18:13631489,
         19:70525124609,21:4485296422913,23:167772161,25:25991531462657,
         26:76861124116481,27:151413703311361,28:1766730974551267606529,
         29:2405286912458753,30:640126220763137,31:46931635677864055013377,
         32:25409026523137,36:2748779069441,37:701179711390136401921,
         38:6597069766657,39:46179488366593,42:1529992420282859521,
         43:7482850493766970889994241,55:4179340454199820289,58:219055085875300925441}


def unresolved(k, binary):
    p = SEEDS[k]
    certify_prime(p)
    assert pow(2,1 << k,p) == p-1 and p & (p+1)
    n = 0
    remaining = []
    for e,d,path in stops(p):
        n += 1
        if d in (1,3):
            remaining.append((e,d,path))
            continue
        if d >= 1 << 71 or gcd(d,35) != 1 or (d < 8192 and d not in SURVIVORS):
            continue
        if not closes(binary,d,(path,)):
            remaining.append((e,d,path))
    return n,remaining


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('binary', type=Path)
    ap.add_argument('indices', nargs='*', type=int)
    args = ap.parse_args()
    assert __debug__
    for k in args.indices or sorted(SEEDS):
        print(k, *unresolved(k, args.binary.resolve()), flush=True)
