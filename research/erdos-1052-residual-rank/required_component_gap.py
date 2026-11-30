"""Rational gap for optional components and positive controls at the five known numbers."""

from fractions import Fraction
from itertools import combinations, product
from math import prod


def optional_gap(target, slots, least=1):
    """Lower bound for 1-V/target whenever V<target uses at most slots factors."""
    numerator, denominator = target.as_integer_ratio()
    assert numerator > denominator > 0 and slots >= 0 and least >= 1
    initial = 1 - 1 / target
    if slots == 0:
        return initial
    if slots == 1:
        first = max(least, denominator // (numerator - denominator) + 1)
        return 1 - Fraction(denominator * (first + 1), numerator * first)
    direct = initial - Fraction(slots, least + 1)
    if direct > 0:
        return direct
    return Fraction(1, 2 * numerator * (2 * numerator * slots) ** (2**slots - 1))


def required_power_bound(target, required_count, slots, least=1):
    assert required_count > 0
    return int(required_count / optional_gap(target, slots, least))


def demand_primes(increments, available):
    return {p for p in available if any(value % p == 0 for value in increments)}


def check_examples():
    examples = [
        {2: 1, 3: 1},
        {2: 2, 3: 1, 5: 1},
        {2: 1, 3: 2, 5: 1},
        {2: 6, 3: 1, 5: 1, 7: 1, 13: 1},
        {2: 18, 3: 1, 5: 4, 7: 1, 11: 1, 13: 1, 19: 1, 37: 1,
         79: 1, 109: 1, 157: 1, 313: 1},
    ]
    total = 0
    for factors in examples:
        odds = sorted(set(factors) - {2})
        for size in range(len(odds)):
            for group in combinations(odds, size):
                fixed = {2, *group}
                powers = [p**factors[p] for p in fixed]
                increments = [q + 1 for q in powers]
                demand = prod(increments)
                target = Fraction(2 * prod(powers), demand)
                rest = set(factors) - fixed
                forced = demand_primes(increments, rest)
                spent = (demand & -demand).bit_length() - 1
                slots = factors[2] + 1 - spent - len(forced)
                assert forced and len(rest - forced) <= slots
                least = min(p**factors[p] for p in rest)
                optional = prod(Fraction(p**factors[p] + 1, p**factors[p]) for p in rest - forced)
                actual_gap = 1 - optional / target
                # Using the exact optional count also tests the one-slot formula
                # at many distinct partial factorizations.
                for count in {slots, len(rest - forced)}:
                    for lower in {1, least}:
                        assert optional_gap(target, count, lower) <= actual_gap
                        assert min(p**factors[p] for p in forced) <= required_power_bound(
                            target, len(forced), count, lower)
                total += 1
    return total


def check_rational_targets():
    total = 0
    for target in {Fraction(a, b) for a in range(2, 13) for b in range(1, a)}:
        for slots in range(4):
            for lower in (1, 4):
                floor = optional_gap(target, slots, lower)
                for size in range(slots + 1):
                    for values in product(range(lower, 9), repeat=size):
                        abundance = prod(Fraction(x + 1, x) for x in values)
                        if abundance < target:
                            assert 0 < floor <= 1 - abundance / target
                            total += 1
    return total


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Run with assertions enabled.")
    print("Partial factorizations:", check_examples(), flush=True)
    print("Rational products:", check_rational_targets(), flush=True)
