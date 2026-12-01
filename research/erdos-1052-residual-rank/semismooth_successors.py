"""Enumerate free powers whose successor may use exactly one further unknown prime."""
from array import array
from bisect import bisect_left, bisect_right
from functools import lru_cache
from math import gcd, isqrt, prod


def v2(n):
    return (n & -n).bit_length() - 1


@lru_cache(2)
def odd_primes(limit):
    flags = bytearray([1]) * ((limit+1)//2)
    if flags:
        flags[0] = 0
    for p in range(3, isqrt(limit)+1, 2):
        if flags[p//2]:
            start = p*p//2
            flags[start::p] = bytes((len(flags)-1-start)//p+1)
    return array("I", (2*i+1 for i, flag in enumerate(flags) if flag))


def prime_cover(limit):
    # Adjacent search states use slightly different cutoffs. Reuse one sieve
    # for all intervals of the same binary size.
    return odd_primes(1 << max(10, (limit-1).bit_length()))


def successor_choices(fixed, demands, need, lower, upper, saturated):
    # With the binary power already selected and two free bases, x+1 can
    # introduce just one further base. Strip every fixed or compulsory divisor
    # into h, giving the unique decomposition x+1 = h*r^j.
    known = fixed.keys() | need.keys()
    limits = {}
    for p, value in fixed.items():
        if p == 2:
            continue
        capacity = 0
        while value % p == 0:
            value //= p
            capacity += 1
        paid = demands
        while paid % p == 0:
            paid //= p
            capacity -= 1
        if capacity:
            limits[p] = capacity
    limits.update((p, None) for p in need)
    remaining_weight = v2(fixed[2]) + 1 - v2(demands)
    # At a compulsory base p, any odd exponent makes p+1 divide its successor.
    weights = {0}
    for p in need:
        possible = {1, v2(p+1)} if gcd(p+1, saturated) == 1 else {1}
        weights = {w + b for w in weights for b in possible}
    pair_weights = {remaining_weight - w for w in weights}
    smallest = min(pair_weights)
    highest = max(pair_weights)
    primes = prime_cover(upper)
    higher = {}
    for i in range(bisect_right(primes, isqrt(upper))):
        p = primes[i]
        x = p*p
        while x <= upper:
            higher[x] = p
            x *= p
    terms = list(limits.items())
    choices = {}
    unfunded = demands // gcd(demands, 2*prod(fixed.values()))
    for p in need:
        while unfunded % p == 0:
            unfunded //= p

    def test(h, b, r, power):
        if r in known:
            return
        rw = v2(r+1) if gcd(r+1, saturated) == 1 else 1
        if b+1 not in pair_weights and b+rw not in pair_weights:
            return
        x = h*power-1
        if gcd(x+1, saturated) != 1 or any(x % p == 0 for p in known):
            return
        if unfunded > 1:
            remaining = unfunded // gcd(unfunded, x)
            while remaining % r == 0:
                remaining //= r
            if remaining != 1:
                return
        base = higher.get(x)
        if base is None:
            i = bisect_left(primes, x)
            if i == len(primes) or primes[i] != x:
                return
            base = x
        if base != r:
            choices[x] = (base, r)

    def extend(i, h, b):
        if i < len(terms):
            p, capacity = terms[i]
            e = 0
            while h <= (upper+1)//3 and (capacity is None or e <= capacity):
                extend(i+1, h, b)
                h *= p
                e += 1
            return
        lo = (lower + h)//h
        hi = (upper+1)//h
        if hi < 3:
            return
        # For j=1 and large compulsory residue modulus, walk the progression
        # and binary-search the sieve. For small moduli walk the prime list.
        modulus = 1 << max(1, smallest-b)
        if modulus >= 32:
            for r in range(((max(3,lo)+modulus)//modulus)*modulus-1, hi+1, modulus):
                k = bisect_left(primes, r)
                if k < len(primes) and primes[k] == r:
                    test(h,b,r,r)
        else:
            for k in range(bisect_left(primes, max(3,lo)), bisect_right(primes,hi)):
                r = primes[k]
                if (r+1) % modulus == 0:
                    test(h,b,r,r)
        for k in range(bisect_right(primes, isqrt(hi))):
            r = primes[k]
            if (r+1) % modulus:
                continue
            power = r*r
            while power <= hi:
                if power >= lo:
                    test(h,b,r,power)
                power *= r

    for b in range(1, min(highest-1, (upper+1).bit_length()-1) + 1):
        extend(0, 1 << b, b)
    return choices


def bounded_successors(fixed, missing, lower, upper, saturated, free):
    """Stream every odd power in the interval, with exact successor factors."""
    primes = prime_cover(upper)
    factors = array("H", [0]) * ((upper+1)//2+1)
    for i in range(bisect_right(primes, isqrt(upper+1))):
        p = primes[i]
        start = p*p//2
        count = (len(factors)-1-start)//p + 1
        factors[start::p] = array("H", [p]) * count

    def candidates():
        for i in range(bisect_left(primes, lower), bisect_right(primes, upper)):
            yield primes[i], primes[i]
        for i in range(bisect_right(primes, isqrt(upper))):
            p = primes[i]
            x = p*p
            while x <= upper:
                if x >= lower:
                    yield x, p
                x *= p

    for x, base in candidates():
        if base in fixed or gcd(x+1, saturated) != 1:
            continue
        z = (x+1) >> v2(x+1)
        extra = set()
        while z > 1:
            r = factors[z//2] or z
            if r not in fixed and r not in missing:
                extra.add(r)
            while z % r == 0:
                z //= r
        if len(extra) <= free - int(base not in missing):
            yield x, base, extra
