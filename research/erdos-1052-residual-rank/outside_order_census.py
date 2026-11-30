"""Classify unitary perfect numbers for an upper bound on every outside order."""
import argparse
from functools import cache
from fractions import Fraction
from math import gcd, isqrt, prod
import subprocess


def v2(n):
    return (n & -n).bit_length() - 1


@cache
def factor(n):
    if n < 1:
        raise ValueError(n)
    raw = subprocess.check_output(["factor", str(n)], text=True).split(":")[1]
    values = tuple(map(int, raw.split()))
    assert prod(values) == n and all(prime(p) for p in set(values))
    return values


@cache
def prime(p):
    if p <= 1_000_000:
        return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))
    for q in set(factor(p - 1)):
        if not any(pow(a, p - 1, p) == 1 and gcd(pow(a, (p-1)//q, p)-1, p) == 1
                   for a in range(2, 2000)):
            return False
    return True


def prime_count_bound(a):
    limit = (1 << a) + 1
    product = 1
    count = 0
    p = 3
    while product*p <= limit:
        product *= p
        count += 1
        p += 2
        while not prime(p):
            p += 2
    return count


@cache
def trial_primes():
    return tuple(p for p in range(3,4096,2) if prime(p))


def can_supply_binary(a, pool):
    remaining = (1 << a) + 1
    capacity = sum(v2(p+1) for p in pool)
    for p in trial_primes():
        if remaining % p == 0:
            if p not in pool:
                capacity += v2(p+1)
            while remaining % p == 0:
                remaining //= p
    # Each unseen seed prime exceeds 2^12 and supplies at most two powers
    # of two. At even a it is 1 modulo 4 and supplies just one.
    capacity += (1 if a % 2 == 0 else 2)*((remaining.bit_length()-1)//12)
    return a+1 <= capacity


@cache
def seed_factors_at(a):
    u = a//2
    if a % 4 == 2:
        middle = 1 << ((u+1)//2)
        square_base = (1 << u)+1
        low, high = square_base-middle, square_base+middle
        assert low*high == (1 << a)+1
        return tuple(sorted(factor(low)+factor(high)))
    return factor((1 << a)+1)


def search(a, outside):
    seed = (1 << a) + 1
    if not can_supply_binary(a,outside):
        return [], 0
    seed_factors = seed_factors_at(a)
    bases = tuple(sorted(set(seed_factors) | outside))
    shifts = {p: v2(p + 1) for p in bases}
    if sum(shifts.values()) < a + 1:
        return [], 0
    needed = {p: seed_factors.count(p) for p in set(seed_factors)}
    results = []
    nodes = 0

    def visit(target, remaining, demands, chosen, least, binary_left, odd_part):
        nonlocal nodes
        nodes += 1
        h = len(remaining)
        if target == 1:
            if binary_left == 0 and all(p in chosen for p in demands):
                results.append((1 << a)*odd_part)
            return
        if target < 1 or h == 0 or binary_left <= 0:
            return
        if sum(shifts[p] for p in remaining) < binary_left:
            return
        if sum(p in demands for p in remaining) > binary_left:
            return
        # If all h remaining prime powers exceed h*target/(target-1), then
        # their abundancy is less than target, by Bernoulli's inequality.
        num, den = target.numerator, target.denominator
        low = max(least + 1, (den + (num-den) - 1)//(num-den))
        high = h*num//(num-den)
        feasible = []
        upper = Fraction(1)
        for p in remaining:
            e = max(1, demands.get(p, 0))
            x = p**e
            while x < low:
                e += 1
                x *= p
            upper *= Fraction(x+1, x)
            feasible.append((p,e,x))
        if upper < target:
            return
        for p, e, x in feasible:
            while x <= high:
                weight = v2(x+1)
                if weight <= binary_left:
                    quotient = (x+1) >> weight
                    updated = demands.copy()
                    ok = True
                    for q in bases:
                        while quotient % q == 0:
                            quotient //= q
                            updated[q] = updated.get(q, 0) + 1
                        if q in chosen and updated.get(q, 0) > chosen[q]:
                            ok = False
                            break
                    if ok and quotient == 1:
                        chosen[p] = e
                        visit(target * Fraction(x, x+1), tuple(q for q in remaining if q != p),
                              updated, chosen, x, binary_left-weight, odd_part*x)
                        del chosen[p]
                x *= p
                e += 1

    visit(Fraction(1 << (a+1), seed), bases, needed, {}, 0, a+1, 1)
    return results, nodes


def classify(X):
    outside = set()
    for d in range(1, X+1):
        outside.update(factor((1 << d)-1))
    D = sum(v2(p+1) for p in outside)
    cap = min((k*(D+(1 << (k+1))))//(k-2)-1 for k in range(3,20))
    total = 0
    last = 0
    solutions = []
    for a in range(1,cap+1):
        if a+1 > D+2*prime_count_bound(a):
            continue
        found, nodes = search(a,outside)
        if nodes:
            last = a
        total += nodes
        solutions += found
    assert len(solutions)==len(set(solutions))
    return X,len(outside),D,cap,last,total,sorted(solutions)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cutoffs", type=int, nargs="+")
    for cutoff in parser.parse_args().cutoffs:
        if cutoff < 1:
            raise ValueError(cutoff)
        print(classify(cutoff),flush=True)
