"""Choose a required base before the least remaining component if it forces a new prime."""
from functools import cache, lru_cache
from math import gcd

from period_mass_bound import SmallPrimes


def component_bit_bound(product, demands, slots, limit):
    # In increasing order the next component x <= 2*P*s/(2*P-D)-1.
    # At the following levels the positive integral deficiency is at least one.
    upper = 2*product*slots//(2*product-demands) - 1
    for remaining in range(slots-1, 0, -1):
        product *= upper
        upper = 2*product*remaining - 1
        if upper.bit_length() > limit:
            return None
    return upper.bit_length()


@cache
def small_sieve():
    return SmallPrimes(200000)


@lru_cache(16384)
def successor_head(p, e):
    plus = p**e + 1
    odd_part = plus // (plus & -plus)
    factors, remainder = small_sieve().split(odd_part)
    return frozenset(factors), remainder


def forced_exponents(fixed, missing, need, saturated, free, max_bits):
    known = fixed.keys() | missing
    for p in sorted(missing - {2}):
        e, power = 1, p
        choices = []
        while power.bit_length() <= max_bits:
            if power >= need[p] and gcd(power+1, saturated) == 1:
                factors, remainder = successor_head(p, e)
                new = factors - known
                if len(new) <= free:
                    for q in known:
                        while remainder % q == 0:
                            remainder //= q
                    # A residual factor lies outside all known or head factors.
                    if len(new) + int(remainder > 1) <= free:
                        if not new:
                            break
                        choices.append((power,new))
            e += 1
            power *= p
        else:
            return p, choices
    return None
