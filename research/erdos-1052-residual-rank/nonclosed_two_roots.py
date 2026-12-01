"""Two trees of comparable binary weight when the fixed odd cofactor forces a root."""

import argparse
from collections import Counter
from functools import cache
from math import gcd, prod
from equal_tree_losses import trees
from forest_weight_gap import KNOWN, factors


@cache
def odd_parts(m):
    powers = []
    divisors = [1]
    for p in factors(m):
        q, choices = 1, [1]
        while m % (q*p) == 0:
            q *= p
            choices.append(q)
        powers.append(q)
        divisors = [x*y for x in divisors for y in choices]
    C = prod(q+1 for q in powers)
    return C, divisors


def verify_known(limit):
    from itertools import combinations
    known = set()
    for n, a, fs in KNOWN:
        simple = [p for p, e in fs.items() if e == 1]
        for k in range(2, len(simple)+1):
            for selected in combinations(simple, k):
                m = (n >> a) // prod(selected)
                if m > limit:
                    continue
                C, _ = odd_parts(m)
                deficit = (C // (C & -C)) // gcd(C // (C & -C), m)
                if deficit == 1:
                    continue
                roots = [p for p in selected if all((q+1) % p for q in selected)]
                if len(roots) != 2:
                    continue
                q = min(factors(deficit))
                assert q in roots
                Q = next(p for p in roots if p != q)
                result = trees(m, (q, Q))
                assert result is not None and result[0] == set(selected)
                (_, h), (_, H) = result[1]
                if H <= 2*h:
                    known.add((n, m, q, Q, h, H))
    return known


def run(limit):
    counts = Counter()
    hits = set()
    for m in range(1, limit+1, 2):
        C, divisors = odd_parts(m)
        Codd = C // (C & -C)
        deficit = Codd // gcd(Codd, m)
        if deficit == 1:
            continue
        counts["nonclosed cofactors"] += 1
        mandatory = factors(deficit)
        if len(mandatory) > 2 or prod(mandatory) != deficit or gcd(deficit, m) != 1:
            continue
        q = min(mandatory)
        first = trees(m, (q,))
        if first is None:
            continue
        support, [(b, h)] = first
        if m % b or (b << h) >= 2*q:
            continue
        counts["possible first trees"] += 1
        core_weight = (C & -C).bit_length()-1
        for H in range(1, 2*h+1):
            a = H+h+core_weight-1
            seed = (1 << a)+1
            N = seed*Codd*b
            D = m*q
            common = gcd(N, D)
            num, den = N//common, D//common
            # If Q is prime and num > 1, Q = num and the remaining debit is den.
            candidates = (den,) if num > 1 else divisors
            for d in candidates:
                if m % (b*d) or d % den:
                    continue
                Q = num * (d//den)
                if Q == q or Q in support or gcd(Q,m) != 1 or not (d << (H-1)) < Q < (d << H):
                    continue
                if len(mandatory) == 2 and Q != mandatory[1]:
                    continue
                counts["candidate second roots"] += 1
                result = trees(m, (q, Q))
                if result is None or result[1] != [(b, h), (d, H)]:
                    continue
                S = result[0]
                n = (m << a)*prod(S)
                if seed*C*prod(p+1 for p in S) == 2*n:
                    hits.add((n, m, q, Q, h, H))
    print(dict(counts))
    print("All completions:", sorted(hits))
    assert verify_known(limit) <= hits
    if limit == 100001:
        assert {n for n, *_ in hits} == {87360} and len(hits) == 5
    return hits


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("limit", type=int, nargs="?", default=100001)
    args = parser.parse_args()
    if not __debug__ or not 1 <= args.limit <= 100001:
        raise ValueError("Enable assertions and choose a cutoff from 1 through 100001.")
    run(args.limit)
