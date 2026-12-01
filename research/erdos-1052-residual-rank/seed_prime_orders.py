"""Verify order restrictions for a bounded set of repeated binary-seed primes."""

from argparse import ArgumentParser
from functools import cache
from check_ternary_closure import certify_primes


@cache
def prime_factors(n):
    parts = []
    p = 2
    while p*p <= n:
        while n % p == 0:
            parts.append(p)
            n //= p
        p += 1
    if n > 1:
        parts.append(n)
    return tuple(parts)


def primes(n):
    return [p for p in range(3, n+1, 2) if prime_factors(p) == (p,)]


@cache
def order(p):
    x = 1
    for i in range(1, p):
        x = 2*x % p
        if x == 1:
            return i
    raise AssertionError(p)


def strip(n, bases):
    for p in bases:
        while n % p == 0:
            n //= p
    return n


def passes(n):
    return n == 1 or all(n == b or pow(b, n-1, n) == 1 for b in (2, 3, 5, 7))


def bad_indices(a, orders):
    h = a & -a
    u = a // h
    return sum(2*h*d not in orders for d in range(1, u+1, 2) if u % d == 0)


def enumerate_cases(bases):
    orders = {order(p) for p in bases if order(p) % 2 == 0} | {6}
    bound = max(orders) // 2
    candidates = set(range(1, bound+1))
    fermat = []
    h = 1
    while h <= bound:
        F = (1 << h) + 1
        if strip(F, bases) == 1:
            if h >= 4:
                fermat.append(h)
            candidates.update(h*p for p in bases if F % p == 0)
        h *= 2
    for s in range(3, bound+1):
        odd = s // (s & -s)
        if odd > 1:
            for p in primes(min(prime_factors(odd))):
                a = s*p
                if bad_indices(a, orders) <= 1:
                    candidates.add(a)
    rows = {}
    for a in sorted(candidates):
        seed = (1 << a) + 1
        rest = strip(seed, bases)
        if rest != 1 and seed // rest in (1, 3):
            continue
        if passes(rest):
            rows[a] = rest
    return orders, fermat, rows


def run(gp):
    cases = [(primes(13), [], [1,2,3,5,6,9,10,15]),
             (primes(17), [4], [1,2,3,4,5,6,9,10,15]),
             (primes(251), [4],
              [1,2,3,4,5,6,7,9,10,12,14,15,18,20,21,25,26,27,28,29,30,41,49,53,92]),
             ([p for p in primes(251) if p != 17], [],
              [1,2,3,5,6,7,9,10,12,14,15,18,21,25,26,27,29,30,41,49,53])]
    certain = set()
    for bases, expected_fermat, expected in cases:
        orders, fermat, rows = enumerate_cases(bases)
        assert list(rows) == expected and fermat == expected_fermat
        certain.update(q for q in rows.values() if q != 1)
        # Direct cross-check including primes outside the finite enumeration.
        for a in range(1, 513):
            seed = (1 << a) + 1
            rest = strip(seed, bases)
            if not passes(rest) or rest > 1 and seed // rest in (1, 3):
                continue
            if a in rows:
                continue
            h = a & -a
            p = a // h
            assert h in fermat and prime_factors(p) == (p,) and seed // rest == (1 << h)+1
        print("bases through", max(bases), "17 allowed", 17 in bases,
              "half-order bound", max(orders)//2, "Fermat exponents", fermat,
              "finite exponents", list(rows), flush=True)
    certify_primes(certain, gp)
    print("PARI-certified prime residuals:", len(certain))


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--gp", default="gp")
    args = parser.parse_args()
    if not __debug__:
        raise ValueError("Enable assertions.")
    run(args.gp)
