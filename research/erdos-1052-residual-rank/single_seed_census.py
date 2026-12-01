"""Search all odd cofactors through the cutoff with composite oddpart(a) and at most one simple seed prime."""

from collections import Counter
from functools import cache
from math import gcd, prod
import argparse
from equal_tree_losses import trees
from forest_weight_gap import factors
from fixed_binary_ordered import full_factors
from nonclosed_two_roots import odd_parts


@cache
def prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17):
        if p == n:
            return True
        if n % p == 0 or pow(p, n-1, n) != 1:
            return False
    return full_factors(n) == ((n, 1),)


def run(limit):
    counts = Counter()
    answers = set()
    exponents = []
    for a in range(1, ((limit-1).bit_length()-1)**2 + 1):
        u = a // (a & -a)
        divisors = factors(u)
        if not divisors or divisors == [u]:
            continue
        p = min(divisors)
        floor = (1 << (a//p)) + 1
        if floor > limit:
            continue
        seed = (1 << a) + 1
        admitted = []
        # g is the product of binary-seed factors absorbed in the fixed cofactor.
        for g in range(floor, min(limit, seed) + 1, 2):
            if seed % g:
                continue
            q = seed // g
            if q != 1 and (g % q == 0 or not prime(q)):
                continue
            admitted.append(g)
            for m in range(g, limit+1, 2*g):
                if gcd(seed,m) != g:
                    continue
                counts["cofactor / exponent cases"] += 1
                C, _ = odd_parts(m)
                Codd = C // (C & -C)
                supplied = seed*Codd
                outside = supplied // gcd(supplied,m)
                if gcd(outside,m) != 1:
                    continue
                roots = set(factors(Codd)) - set(factors(m))
                if q > 1:
                    roots.add(q)
                if prod(roots) != outside:
                    continue
                closure = trees(m, sorted(roots))
                if closure is None:
                    continue
                support, _ = closure
                n = (m << a) * prod(support)
                if seed*C*prod(p+1 for p in support) == 2*n:
                    answers.add((n, m, a))
        if admitted:
            exponents.append(a)
    print("Seed factorizations meeting the cofactor bound at exponents:", exponents)
    print(dict(counts), "unitary perfect completions:", sorted(answers))
    if limit == 100001:
        assert not answers


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("limit", type=int, nargs="?", default=100001)
    args = parser.parse_args()
    if not __debug__ or not 3 <= args.limit <= 100001:
        raise ValueError("Enable assertions and choose a cutoff from 3 through 100001.")
    run(args.limit)
