"""Classify two simple-prime trees with equal normalized losses at small fixed cofactors."""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations
from math import gcd, isqrt, lcm, prod

from fixed_binary_ordered import full_factors
from forest_weight_gap import KNOWN, weight


def cofactor_profiles(limit):
    divisors = [[] for _ in range(limit + 1)]
    sigma = [1] * (limit + 1)
    for p in range(1, limit + 1, 2):
        for m in range(p, limit + 1, 2*p):
            divisors[m].append(p)
        if len(divisors[p]) != 2:
            continue
        power = p
        while power <= limit:
            for m in range(power, limit + 1, 2*power):
                if (m // power) % p:
                    sigma[m] *= power + 1
            power *= p
    for m in range(1, limit + 1, 2):
        for b, d in combinations(divisors[m], 2):
            if m % (b*d) == 0:
                yield m, sigma[m], b, d


def odd_divisors(n):
    n //= n & -n
    values = [1]
    for p, e in full_factors(n):
        values = [x * p**i for x in values for i in range(e + 1)]
    return values


@cache
def order_four(v):
    assert v > 1 and v % 2 == 1
    value = 4 % v
    order = 1
    while value != 1:
        order += 1
        value = value*4 % v
    return order


@cache
def seed_residues(v, t):
    return {h for h in range(order_four(v)) if (pow(4, h, v)*(1 << t) + 1) % v == 0}


def cover_large(v, t, delta):
    period = lcm(360, order_four(v))
    remaining = {h for h in range(period) if h % order_four(v) in seed_residues(v, t)}
    used = []
    for prime in (3, 5, 7, 13, 17, 19, 31, 37, 41, 61, 73):
        modulus = v*prime
        cycle = order_four(modulus)
        if period % cycle:
            continue
        squares = {x*x % prime for x in range(prime)}
        allowed = set()
        for h in range(cycle):
            x2 = pow(4, h, modulus)
            seed = ((1 << t)*x2 + 1) % modulus
            if seed % v:
                continue
            root_product = seed // v
            if root_product % prime and (delta*delta*x2 + 4*root_product) % prime in squares:
                allowed.add(h)
        survivors = {h for h in remaining if h % cycle in allowed}
        if survivors != remaining:
            used.append(prime)
        remaining = survivors
        if not remaining:
            # Each endpoint exceeds X/2, so the excluded zero residues are
            # necessary once 2^(H-1) is at least every prime used.
            return range(1, max(used).bit_length() + 1), used
    raise ValueError(("uncovered residue classes", v, t, delta, sorted(remaining)[:4]))


def possible_heights(m, sigma, b, d):
    odd_sigma = sigma // (sigma & -sigma)
    A = odd_sigma*b*d
    common = gcd(m, A)
    u, v = A // common, m // common
    t = (sigma & -sigma).bit_length() - 2
    if u > 1:
        # A prime dividing u is one endpoint. Both endpoints exceed 2^(H-1).
        return range(1, (2*u).bit_length()), "fixed root"
    if v % 8 != 1:
        # For H >= 2, P and Q agree modulo 8 because d-b is even.
        return (1,), "modulo eight"
    K = v*((d-b)//2)**2 + (1 << t)
    if isqrt(v)**2 == v:
        # (sqrt(v)*(P+Q)/2)^2 - 1 = K*4^H. One neighbor has valuation one.
        heights = set()
        for s in odd_divisors(K):
            for Y in (2*s-1, 2*s+1):
                numerator = Y*Y-1
                if numerator <= 0 or numerator % K:
                    continue
                power = numerator // K
                exponent = power.bit_length() - 1
                if exponent >= 2 and exponent % 2 == 0 and 1 << exponent == power:
                    heights.add(exponent // 2)
        return heights, "square denominator"
    if isqrt(v*K)**2 == v*K:
        # (v*y - sqrt(v*K)*X) * (v*y + sqrt(v*K)*X) = v.
        return range(1, v.bit_length()), "square coefficient"
    if not seed_residues(v, t):
        return (), "seed order"
    heights, primes = cover_large(v, t, d-b)
    return heights, "residue cover"


def trees(m, roots):
    seen = set()
    outputs = []
    for root in roots:
        if root < 3 or full_factors(root) != ((root, 1),):
            return None
        stack = [root]
        debit, H = 1, 0
        while stack:
            p = stack.pop()
            if p in seen or m % p == 0:
                return None
            seen.add(p)
            H += weight(p)
            for child, e in full_factors(p + 1):
                if child == 2:
                    continue
                if m % child == 0:
                    debit *= child**e
                elif e == 1:
                    stack.append(child)
                else:
                    return None
        outputs.append((debit, H))
    return seen, outputs


def check_height(m, sigma, b, d, H):
    t = (sigma & -sigma).bit_length() - 2
    a = 2*H + t
    seed = (1 << a) + 1
    scaled = (sigma // (sigma & -sigma)) * b * d * seed
    if scaled % m:
        return None
    gap = (d-b) << H
    discriminant = gap*gap + 4*(scaled // m)
    total = isqrt(discriminant)
    if total*total != discriminant or (total-gap) % 2:
        return None
    P = (total-gap) // 2
    Q = P+gap
    if not (b << (H-1)) < P < (b << H) or not (d << (H-1)) < Q < (d << H):
        return None
    forest = trees(m, (P, Q))
    if forest is None:
        return None
    support, profiles = forest
    if profiles != [(b, H), (d, H)]:
        return None
    n = (m << a)*prod(support)
    if seed*sigma*prod(p+1 for p in support) != 2*n:
        return None
    return n, m, b, d, H, P, Q


def known_representations(limit):
    answers = set()
    for n, a, exponents in KNOWN:
        simple = sorted(p for p, e in exponents.items() if e == 1)
        for k in range(2, len(simple) + 1):
            for selected in combinations(simple, k):
                m = (n >> a) // prod(selected)
                if m > limit:
                    continue
                roots = [p for p in selected if all((q+1) % p for q in selected)]
                if len(roots) != 2:
                    continue
                P, Q = sorted(roots)
                result = trees(m, (P, Q))
                assert result is not None and result[0] == set(selected)
                (b, H), (d, H2) = result[1]
                if H == H2 and (d-b)*(1 << H) == Q-P:
                    answers.add((n, m, b, d, H, P, Q))
    return answers


def run(limit):
    classes = Counter()
    answers = set()
    for m, sigma, b, d in cofactor_profiles(limit):
        heights, reason = possible_heights(m, sigma, b, d)
        classes[reason] += 1
        for H in heights:
            result = check_height(m, sigma, b, d, H)
            if result is not None:
                answers.add(result)
    print("Profiles:", sum(classes.values()), dict(classes))
    print("All solutions and representations:", sorted(answers))
    assert known_representations(limit) <= answers
    if limit == 100001:
        assert answers == {(87360, 21, 3, 7, 1, 5, 13)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("limit", type=int, nargs="?", default=100001)
    args = parser.parse_args()
    if not __debug__ or not 1 <= args.limit <= 100001:
        raise ValueError("Enable assertions and choose a cutoff from 1 through 100001.")
    run(args.limit)
