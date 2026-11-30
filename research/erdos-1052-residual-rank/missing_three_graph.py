"""A gap for all forests rooted at 1 and 3, with other registers bounded in mass."""
from argparse import ArgumentParser
from fractions import Fraction
from functools import cache
from math import isqrt
from pathlib import Path
import subprocess

W = 2**112


@cache
def possible_prime(x):
    # A failed Fermat test is conclusive. False positives only enlarge the graph.
    return all(x == p or pow(p, x - 1, x) == 1 for p in (2, 3, 5, 7, 11, 13, 17))


def root_floor(x, e):
    if e == 2:
        return isqrt(x)
    lo, hi = 1, 1 << ((x.bit_length() + e - 1) // e)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid**e <= x:
            lo = mid
        else:
            hi = mid
    return lo


@cache
def possible_base(x):
    if possible_prime(x):
        # Even a pseudoprime may safely be left as a separate base group.
        return x
    if x % 3 == 2:
        return None
    for e in range(2, x.bit_length()):
        if not possible_prime(e) and e != 2:
            continue
        y = root_floor(x, e)
        if y**e == x:
            # y can be 2 mod 3, even when x is 1 mod 3. Descending to
            # the minimal integer base avoids rejecting a true prime power.
            return minimal_base(y)
    return None


@cache
def minimal_base(x):
    for e in range(2, x.bit_length()):
        y = root_floor(x, e)
        if y**e == x:
            return minimal_base(y)
    return x


def log_bounds(q):
    partial = Fraction(0)
    j, term = 1, Fraction(W, q)
    while True:
        partial += term / j
        term /= q
        below = partial - term / (j + 1)
        if term < 1:
            return below.numerator // below.denominator, -(-partial.numerator // partial.denominator)
        partial = below
        j += 2
        term /= q


def graph(h, include_cost=False):
    limit = 2**h
    todo, parent, base = [1, 3], {}, {}
    while todo:
        x = todo.pop()
        q = 2*x - 1
        while q < limit:
            if q >= 5 and q % 3:
                p = possible_base(q)
                if p:
                    assert q not in parent
                    parent[q], base[q] = x, p
                    todo.append(q)
            q = 2*q + 1
    ordered = sorted(parent)
    indices = {x: i for i, x in enumerate(ordered)}
    groups = {p: i for i, p in enumerate(sorted(set(base.values())))}
    result = []
    for q in ordered:
        row = (indices.get(parent[q], -1), groups[base[q]], *log_bounds(q))
        if include_cost:
            row += (((q + 1) & -(q + 1)).bit_length() - 1,)
        result.append(row)
    return result


def check(binary, h, loss_bits):
    data = graph(h)
    # Every continued path contributes at most 2/(Q-1) beyond the cutoff,
    # and each register's later births contribute less than 4/(Q-1).
    Q = 2**h
    births = sum(row[0] == -1 for row in data)
    tail = Fraction(2*births + 8, Q-1)
    # Other missing paths have 1-1/M <= 2H; hence log M <= 2H/(1-2H).
    other = Fraction(2, 2**loss_bits - 2)
    # Assume a >= loss_bits. The seed reduces log(2) by less than 2^-a.
    ln2_lower = sum(Fraction(2*W, (2*i+1)*3**(2*i+1)) for i in range(50))
    ln2_upper = ln2_lower + Fraction(2*W*9, 101*3**101*8)
    lower = ln2_lower - (tail + other + Fraction(1, 2**loss_bits))*W
    if lower <= 0: raise ValueError('insufficient precision')
    thresholds = [lower.numerator // lower.denominator, -(-ln2_upper.numerator // ln2_upper.denominator)]
    text = '\n'.join([str(len(data)), *(' '.join(map(str, r)) for r in data),
                      ' '.join(map(str, thresholds))])
    print(f'height={h}, births={births}, a>={loss_bits}, H<=2^-{loss_bits}',flush=True)
    return subprocess.run([str(binary.resolve())],input=text,text=True).returncode


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('binary',type=Path); ap.add_argument('height',type=int); ap.add_argument('loss_bits',type=int)
    a = ap.parse_args()
    raise SystemExit(check(a.binary,a.height,a.loss_bits))
