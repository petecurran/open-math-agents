"""Explore missing values whose prime factors are all Mersenne primes."""
from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path

from large_three_registers import HEIGHTS, closes
from mersenne_terminal_choices import branches
from missing_factor_paths import relaxed_base


# Each pair gives the exponents for the certified excluded birth-weight
# thresholds with the simple prime absent and present, respectively.
GATES = {7: (4, 6), 31: (10, 56), 127: (71, 68), 8191: (63, 69),
         131071: (66, 65), 524287: (69, 70), 2147483647: (69, 71),
         2305843009213693951: (71, 70)}
SMOOTH = [3, *GATES]


def values(start=0, d=1, factors=()):
    if d > 3:
        yield d, factors
    for j in range(start, len(SMOOTH)):
        p = SMOOTH[j]
        q, v = d*p, 1
        while q < 2**75:
            yield from values(j+1, q, (*factors, (p, v)))
            q *= p
            v += 1


def weight_possible(d, k, single):
    if d >= 2**k:
        return False
    total = Fraction(0)
    qplus = 2*d
    while qplus <= 2**(k+2):
        q = qplus-1
        if q % 3 and relaxed_base(q):
            if single:
                return qplus < 2**k
            total += Fraction(1, qplus)
            if total > Fraction(1, 2**k):
                return True
        qplus *= 2
    if single:
        return False
    return total + Fraction(2, qplus) > Fraction(1, 2**k)


def gated():
    for d, factors in values():
        odd = [(p,v) for p,v in factors if p != 3]
        if not odd or d < 8192 or d % 7 == 0:
            continue
        k1 = min(GATES[p][int(v == 1)] for p,v in odd)
        k2 = min(GATES[p][0] for p,v in odd)
        single, multiple = weight_possible(d,k1,True), weight_possible(d,k2,False)
        if single or multiple:
            yield d, single, multiple


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--binary', type=Path)
    parser.add_argument('--shard', nargs=2, type=int, default=(0,1))
    args = parser.parse_args()
    todo = sorted(gated())
    selected = todo[args.shard[0]::args.shard[1]]
    print('Gated choices',len(todo),'selected',len(selected),flush=True)
    if args.binary:
        for i,(d,single,multiple) in enumerate(selected):
            # Validate each remaining multiplicity with its fixed full paths.
            survivors = []
            for m, paths, cap, absent in branches(d,75,HEIGHTS):
                if (m == 1 and not single) or (m != 1 and not multiple):
                    continue
                if not closes(args.binary.resolve(),d,paths,cap,HEIGHTS,absent):
                    survivors.append(m)
            if survivors:
                print(d,survivors,flush=True)
            if i%50 == 0:
                print('processed',i,d,flush=True)
        print('complete',len(selected),flush=True)
