"""Necessary terminal paths at every small non-Mersenne factor of a missing value."""
from argparse import ArgumentParser
from functools import cache
from itertools import product
from math import gcd, isqrt
from pathlib import Path

from five_fermat_traces import TRIAL
from large_three_registers import closes
from small_two_registers import relaxed_base, twos


def predecessor(q):
    return (q+1) >> twos(q+1)


def factor(n):
    out = []
    # These certified Mersenne primes also occur in the unbounded-size sweep.
    for degree in (13, 17, 19, 31, 61):
        p = (1 << degree)-1
        if n % p == 0:
            v = 0
            while n % p == 0:
                n //= p
                v += 1
            out.append((p, v))
    for p in range(3, isqrt(n)+1, 2):
        if p*p > n:
            break
        if n % p:
            continue
        v = 0
        while n % p == 0:
            n //= p
            v += 1
        out.append((p, v))
    if n > 1:
        out.append((n, 1))
    return sorted(out)


def long_obstruction(p, e, bits):
    width = 160
    assert e*(p.bit_length()-1) >= width + max(bits, 10)
    low = pow(p, e, 1 << width)
    primes = sorted(set(TRIAL) | {p})
    residues = [(l, pow(p, e, l*l)) for l in primes]
    used = {3, p}
    shift = offset = 0
    while True:
        offset += 1 << shift
        new = (low+offset) % (1 << width)
        if not new:
            return False
        shift = twos(new)
        # All values exceed both the missing ceiling and each trial prime.
        hits = [(l, z+offset) for l, z in residues if (z+offset) % l == 0]
        if len(hits) >= 2 or any(l in used or value % (l*l) for l, value in hits):
            return True
        used.update(l for l, _ in hits)


@cache
def base_paths(p, bits):
    """Collect all ordinary and missing-root alternatives up to 2^bits."""
    assert p > 3 and p & (p+1) and p < 2**bits
    # After this index the initial one-shift steps necessarily collide at p.
    order = 1
    while pow(2, order, p) != 1:
        order += 1
    cutoff = max(1, order+2-twos(p*p-1))
    while (1 << cutoff)*(p.bit_length()-1) < bits+order:
        cutoff += 1

    # A smaller uniform cutoff can be obtained from any primitive-root prime.
    for ell in TRIAL:
        if 2*(ell-1) >= cutoff + twos(p*p-1):
            continue
        if len({pow(2, i, ell) for i in range(ell-1)}) != ell-1:
            continue
        if pow(p, 1 << twos(ell-1), ell) == 1:
            continue
        steps = 2*(ell-1)
        j = max(1, twos(ell-1), steps+2-twos(p*p-1))
        while (1 << j)*(p.bit_length()-1) < bits+steps:
            j += 1
        cutoff = min(cutoff, j)

    options = []
    for j in range(cutoff):
        e = 1 << j
        if e*(p.bit_length()-1) >= max(bits, 10)+160 and long_obstruction(p, e, bits):
            continue
        if e*p.bit_length() > 20000:
            raise ValueError(('unresolved modular trace', p, j))
        path = [p**e]
        seen = {p, 3}
        while True:
            x = predecessor(path[0])
            if x in (1, 3):
                options.append((e, x, tuple(path)))
                break
            if x < 2**bits and x % p == 0:
                options.append((e, x, tuple(path)))
            if any(x % l == 0 for l in seen):
                break
            base = relaxed_base(x)
            if not base:
                break
            seen.add(base)
            path.insert(0, x)
    return options


def choices(d, bits):
    factors = [(p, v) for p, v in factor(d) if p != 3 and p & (p+1)]
    possible = []
    for p, v in factors:
        opts = [(e//v, path) for e, root, path in base_paths(p, bits)
                if e >= v and root in (1, 3, d) and d not in path
                and all(gcd(relaxed_base(q), d) == 1 for q in path[:-1])]
        possible.append(opts)
    for choice in product(*possible):
        paths = tuple(path for _, path in choice)
        bases = [relaxed_base(q) for path in paths for q in path]
        if len(bases) != len(set(bases)):
            continue
        paid_d = sum(predecessor(path[0]) == d for path in paths)
        cap = min((m for m, _ in choice), default=None)
        if cap is not None and cap < max(1, paid_d):
            continue
        yield paths, None if cap is None else cap-paid_d


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('bits', type=int)
    ap.add_argument('--binary', type=Path)
    ap.add_argument('--previous', type=Path)
    args = ap.parse_args()
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    region = range(5, 1 << args.bits, 2)
    if args.previous:
        region = [int(line.split()[0]) for line in args.previous.read_text().splitlines()
                  if line.endswith(' None')]
    for d in region:
        opts = list(choices(d, args.bits))
        remaining = [(paths, cap) for paths, cap in opts if not args.binary
                     or not closes(args.binary.resolve(), d, paths, cap)]
        if remaining:
            print(d, remaining, flush=True)
