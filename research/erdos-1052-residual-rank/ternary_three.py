"""Complete the three-exception classification at base 3, with exact arithmetic."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import gcd, prod

from prime_power_period import THREE_BOUND

HEAD = (19, 73, 163, 487, 1459, 2593)
FLOOR = 10_000
CORE = {3: 1, 5: 1, 7: 1}


def f(x):
    return Q(x + 1, x)


def target(a):
    return Q(2**(a+1), 2**a+1)


@cache
def factor(n):
    assert n > 0
    rest = n
    result = Counter()
    d = 2
    while d*d <= rest:
        while rest % d == 0:
            result[d] += 1
            rest //= d
        d += 1 if d == 2 else 2
    if rest > 1:
        result[rest] += 1
    return result


def prime(n):
    return n > 1 and factor(n) == {n: 1}


@cache
def in_tower(p):
    # gcd(ord_p(2), p-1) = ord_p(2). Strip all factors of 3 from p-1.
    cofactor = p-1
    while cofactor % 3 == 0:
        cofactor //= 3
    return pow(2, 2*((p-1)//cofactor), p) == 1


def certify_tail():
    found = {3}
    cost = Q(0)
    for j in range(1, 13):
        m = 2*3**j
        cutoff = m*8192
        for p in range(1+m, cutoff, m):
            if pow(2,m,p) == 1 and pow(2,m//3,p) != 1 and prime(p):
                found.add(p)
        cost += Q(m, cutoff*(m.bit_length()-1+13))
    bits = (2*3**13).bit_length()-1
    cost += Q(bits+2, 2**(bits-1))
    cost += sum((Q(1,p) for p in found if p > 10_000), Q(0))
    assert sorted(p for p in found if p <= 10_000) == [3,7,*HEAD]
    assert cost < Q(1,3000)
    return cost


def tower_rows():
    options = []
    for p in HEAD:
        exponent = 1
        row = []
        while p**exponent <= FLOOR:
            weight = f(p**exponent)
            row.append((exponent,weight,weight))
            exponent += 1
        # Zero denotes absent or above the enumeration threshold.
        row.append((0,Q(1),f(p**exponent)))
        options.append(row)
    return product(*options)


def smaller_exceptions():
    for p in range(8, 220):
        if not prime(p) or in_tower(p):
            continue
        e = 1
        while p**e < 220:
            if p%3 != 2 or e%2 == 0:
                yield p,e
            e += 1


def obligations(exact):
    required = Counter()
    for p,e in exact.items():
        required.update(factor(p**e + 1))
    return required


def overpaid(exact, required):
    return any(required[p] > e for p,e in exact.items())


def unassigned_outside(exact, required):
    return {p for p in required if p != 2 and p not in exact and not in_tower(p)}


def exclude_small(a, x, p, exact, paid, low, high):
    goal = target(a)
    seed = 2**a+1
    remainder = seed // gcd(seed,5*x)
    assert remainder > 1
    bases = factor(remainder)
    if len(bases) != 1:
        return
    q,minimum = next(iter(bases.items()))
    if q in (5,p) or in_tower(q):
        return
    needed = paid + factor(seed)
    if overpaid(exact,needed) or unassigned_outside(exact,needed) - {q}:
        return
    # The last exception has an odd base, so its shift consumes at least one 2.
    if needed[2]+1 > a+1 or low > goal:
        return
    h = max(minimum,needed[q])
    while q**h < x or (q%3 == 2 and h%2):
        h += 1
    assert high*f(q**h) < goal, (a,x,q,h,exact)


def main():
    cost = certify_tail()
    assert THREE_BOUND*f(5)*f(220)**2 < target(12)
    extras = list(smaller_exceptions())
    core_weight = prod(f(p) for p in CORE)
    seen = 0
    for row in tower_rows():
        heads = {p:e for p,(e,_,_) in zip(HEAD,row) if e}
        tower_low = core_weight*prod(v[1] for v in row)
        tower_high = core_weight*prod(v[2] for v in row)*Q(3000,2999)
        for p,e in extras:
            seen += 1
            x = p**e
            exact = {**CORE,**heads,p:e}
            paid = obligations(exact)
            low, high = tower_low*f(x), tower_high*f(x)
            if low >= 2 or high*f(x) < target(12) or overpaid(exact,paid):
                continue
            if len(unassigned_outside(exact,paid)) > 1:
                continue
            # Since the seed divides 5*x*y, y >= (2^a+1)/(5*x).
            assert high*(1+Q(5*x,2**40+1)) < target(40), (p,e,heads)
            for a in range(12,40,2):
                exclude_small(a,x,p,exact,paid,low,high)
    assert seen == 3840
    print(f"Base 3 tail < 1/3000 ({float(cost):.9f}); all {seen} cases excluded "
          "for every even binary exponent >= 12.")

if __name__ == '__main__':
    main()
