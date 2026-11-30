"""Exact outer bounds for complete paths from a repeated odd predecessor."""
from fractions import Fraction
from functools import cache
from math import isqrt, prod

Q = Fraction
CUTOFF = 16384
HEAD = 12
TOWER = {2: Q(1712810, 1000000), 3: Q(1650573, 1000000), 5: Q(32, 21)}
# The last category uses only the tower prime 3, for every prime b >= 5.


def factor(x):
    return Q(x + 1, x)


def whole(x):
    return Q(x + 1, x - 1)


@cache
def prime_base(x):
    for p in range(2, isqrt(x) + 1):
        if x % p == 0:
            while x % p == 0:
                x //= p
            return p if x == 1 else None
    return x


@cache
def witnessed_tower(p, b):
    if p == 3:
        return True
    if b == 5:
        return False
    residue = 2 % p
    for _ in range(22):
        if residue in (1, p - 1):
            return True
        residue = pow(residue, b, p)
    return False


@cache
def path(x, d, b):
    if x >= CUTOFF:
        return whole(x)
    p = prime_base(x)
    if p is None:
        return Q(1)
    charge = Q(1) if witnessed_tower(p, b) else factor(x)
    if d % p == 0:
        return charge
    child = 2 * x - 1
    choices = [Q(1)]
    while child < CUTOFF:
        choices.append(path(child, d, b))
        child = 2 * child + 1
    return charge * max(*choices, whole(child))


def tower_cap(d, b, m, odd):
    cap = TOWER[b]
    for p in range(3, d + 1, 2):
        if d % p or prime_base(p) != p or not witnessed_tower(p, b):
            continue
        t, v = d, 0
        while t % p == 0:
            t //= p
            v += 1
        # For odd a the seed supplies one additional 3.
        e = m * v + int(odd and p == 3)
        cap *= factor(p**e) / factor(p)
    if m == 1:
        # d is missing. If d is itself a prime power its prime occurs
        # to a strictly higher exponent than the one in this predecessor.
        p = prime_base(d)
        if p is not None and witnessed_tower(p, b) and not (odd and p == 3):
            cap *= factor(p * d) / factor(d)
    if d == 7 and b == 2 and odd:
        # A simple 5 and the odd-a seed cannot both pay a simple 3.
        cap *= max(factor(9) / factor(3), factor(25) / factor(5))
    return cap


def branches(d, b, m):
    top = sorted((path(d * 2**k - 1, d, b) for k in range(1, HEAD + 1)),
                 reverse=True)
    tail = 1 / (1 - Q(2, (d - 1) * 2**HEAD))
    # The last row allows an unrestricted number of births.
    return prod(top[:m] if m <= 10 else top) * tail


def target(a):
    return Q(2**(a + 1), 2**a + 1)


def verify():
    margins = {}
    for d in range(3, 25, 2):
        loss = Q(1, 27 if d == 3 else 90)
        for b in TOWER:
            for m in range(1, 12):
                for odd in (False, True):
                    # m distinct birth shifts cost at least 1+...+m;
                    # a prime dividing d has its own additional shift.
                    a = max(5, m * (m + 1) // 2)
                    a += (a % 2 != int(odd))
                    upper = tower_cap(d, b, m, odd) * branches(d, b, m)
                    margin = 1 - upper / target(a)
                    assert margin > loss, (d, b, m, a, margin)
                    margins[d] = min(margins.get(d, Q(1)), margin)
    # For d >= 25 use whole(d*2^k-1)-1 <= 2/((d-1)*2^k).
    assert TOWER[2] / (1 - Q(2, 24)) < target(5) * (1 - Q(1, 90))
    # If 3, 7 and 31 are unavailable as births from 1, remaining
    # perfect-power candidates 2^k-1 must have odd prime k >= 7.
    # whole(2^k-1)-1 = 2/(2^k-2) <= (64/63)*2^(1-k) for k>=7.
    ordinary_tail = Q(64, 63) * Q(2, 2**7) / (1 - Q(1, 4))
    assert ordinary_tail < Q(1, 27)
    for d, margin in margins.items():
        print(f'd={d:2} lower margin, rounded down: {int(10**6*margin)}/1000000')
    print('726 finite rows and all d >= 25 passed.')


def predecessor(x):
    y = x + 1
    while y % 2 == 0:
        y //= 2
    return y


def single_predecessor_upper(required, omit, terminal=()):
    """On retained paths from 1 and 3, no component below CUTOFF is divisible by 3."""
    if omit in required:
        raise ValueError('cannot omit a required component')
    bases = {prime_base(x): x for x in required}
    forced_child = {predecessor(x): x for x in required if predecessor(x) not in (1, 3)}
    assert all(y in required for y in forced_child)
    assert len(forced_child) == sum(predecessor(x) not in (1, 3) for x in required)

    @cache
    def extend(x):
        if x >= CUTOFF:
            return whole(x)
        p = prime_base(x)
        if x == omit or p is None or p == 3 or (p in bases and bases[p] != x):
            return Q(1)
        if x % 3 == 2 and (predecessor(x) != 3 or p != x):
            return Q(1)
        if x in terminal:
            return factor(x)
        if x in forced_child:
            return factor(x) * extend(forced_child[x])
        child = 2 * x - 1
        options = []
        while child < CUTOFF:
            options.append(extend(child))
            child = 2 * child + 1
        return factor(x) * max([whole(child), *options])

    roots = [2**k - 1 for k in range(3, HEAD + 1, 2)]
    roots += [3 * 2**k - 1 for k in range(1, HEAD + 1)]
    # For roots 2^k-1 beyond HEAD, whole(root)-1 <= 2/(2^k-2).
    # Each 2^k-2 >= 2^k * (1-2^-HEAD), giving the bound below.
    tail1 = 1 / (1 - Q(2, 2**HEAD - 1))
    tail3 = 1 / (1 - Q(1, 2**HEAD))
    return prod(extend(x) for x in roots) * tail1 * tail3


def forced_components():
    required = set()
    for group in ((5, 7, 13), (11, 19, 31)):
        for x in group:
            bound = single_predecessor_upper(required, x)
            assert bound < target(9) * (1 - Q(2, 3000))
            print(f'omitting {x:2}: upper rounded up {1 + (10**6*bound)//1}/1000000')
        required.update(group)


if __name__ == '__main__':
    verify()
    forced_components()
