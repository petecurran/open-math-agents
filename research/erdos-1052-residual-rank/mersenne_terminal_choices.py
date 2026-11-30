"""Account for every Mersenne factor of the second missing value."""
from argparse import ArgumentParser
from math import gcd
from pathlib import Path

from large_three_registers import HEIGHTS, closes
from missing_factor_paths import choices, factor, predecessor, relaxed_base


def route(p, e, d):
    q = p**e
    if q == d:
        return None
    path = [q]
    seen = {3, p}
    while True:
        x = predecessor(path[0])
        if x in (1, 3, d):
            return tuple(path)
        if any(x % l == 0 for l in seen):
            return None
        base = relaxed_base(x)
        if not base or gcd(base, d) > 1:
            return None
        seen.add(base)
        path.insert(0, x)


def branches(d, bits, heights):
    factors = [(p, v) for p, v in factor(d) if p > 3 and p & (p+1) == 0]
    limit = 1 << max(heights)
    banned = set()
    last = 0
    for p, v in factors:
        q = 1
        for m in range(1, max(heights)+1):
            q *= p**v
            if q >= limit:
                break
            banned.add(q)
            last = max(last, m)
        # Other powers never qualify, since these primes do not divide 2^a+1.
        pow_p = p
        while pow_p < limit:
            banned.add(pow_p)
            pow_p *= p
    for ordinary, remaining_cap in choices(d, bits):
        old_paid = sum(predecessor(path[0]) == d for path in ordinary)
        max_m = None if remaining_cap is None else remaining_cap + old_paid
        for m in range(1, min(last, max_m if max_m is not None else last)+1):
            new = [route(p, v*m, d) for p, v in factors]
            if any(path is None for path in new):
                continue
            paths = ordinary + tuple(new)
            bases = [relaxed_base(q) for path in paths for q in path]
            if len(bases) != len(set(bases)):
                continue
            paid = sum(predecessor(path[0]) == d for path in paths)
            if paid <= m:
                yield m, paths, m-paid, ()
        if max_m is None or max_m > last:
            yield 'tail', ordinary, remaining_cap, banned


def remaining(binary, d, bits, heights=HEIGHTS):
    return [m for m, paths, cap, absent in branches(d, bits, heights)
            if not closes(binary, d, paths, cap, heights, absent)]


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('binary', type=Path)
    ap.add_argument('values', nargs='+', type=int)
    args = ap.parse_args()
    for d in args.values:
        print(d, remaining(args.binary.resolve(), d, d.bit_length()), flush=True)
