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


def inherited_bit_bound(fixed, slots, limit):
    """Any subset of the present components also bounds the final completion."""
    from math import prod
    sizes = sorted((x for p,x in fixed.items() if p != 2),reverse=True)
    product = prod(fixed.values())
    demands = prod(x+1 for x in fixed.values())
    best = component_bit_bound(product,demands,slots,limit)
    for x in sizes:
        product //= x
        demands //= x+1
        slots += 1
        bound = component_bit_bound(product,demands,slots,best or limit)
        if bound is not None:
            best = bound
        if slots > 12:
            break
    return best


@cache
def small_sieve():
    return SmallPrimes(200000)


@lru_cache(16384)
def successor_head(p, e):
    plus = p**e + 1
    odd_part = plus // (plus & -plus)
    factors, remainder = small_sieve().split(odd_part)
    return frozenset(factors), remainder


def forced_exponents(fixed, missing, need, saturated, free, max_bits, max_weak=0, unpaid=1, large_count=0, max_twos=None):
    best = None
    best_score = None
    known = fixed.keys() | missing
    for p in sorted(missing - {2}):
        e, power = 1, p
        choices = []
        weak = 0
        while power.bit_length() <= max_bits:
            if (power >= need[p] and gcd(power+1, saturated) == 1
                    and (max_twos is None or (power+1) % (1 << (max_twos+1)) != 0)):
                factors, remainder = successor_head(p, e)
                new = factors - known
                used = max(len(new), large_count + sum(unpaid % q != 0 for q in new))
                if used <= free:
                    for q in known:
                        while remainder % q == 0:
                            remainder //= q
                    # A residual factor lies outside all known or head factors.
                    # Existing unnamed factors of unpaid exceed the small sieve.
                    # A cofactor coprime to that debt needs another distinct prime.
                    common = gcd(remainder,unpaid)
                    while common > 1:
                        remainder //= common
                        common = gcd(remainder,common)
                    if used + int(remainder > 1) <= free:
                        weak += int(not new)
                        if weak > max_weak:
                            break
                        choices.append((power,new))
            e += 1
            power *= p
        else:
            score = (weak, len(choices))
            if weak == 0:
                return p, choices
            if best_score is None or score < best_score:
                best, best_score = (p, choices), score
    return best
