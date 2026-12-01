"""Enumerate unitary perfect numbers of prescribed prime support.

The ordered search and the bound when only one free base remains follow
@Baseball6438's event notes #824412 and #824595. The smooth-successor
enumeration and the seed witness table extend the search beyond nine odd bases.
"""

from argparse import ArgumentParser
from array import array
from bisect import bisect_left, bisect_right
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt, prod
from pathlib import Path
from subprocess import check_output
import json

from check_ternary_closure import certify_primes
from fixed_binary_ordered import full_factors
from semismooth_successors import bounded_successors, successor_choices
from compulsory_power_exterior import inherited_bit_bound, forced_exponents
from residual_prime_debt import coprime_parts, progression_divisor, pure_or_neighbor


def v2(n):
    return (n & -n).bit_length() - 1


def valuation(n, p):
    exponent = 0
    while n % p == 0:
        n //= p
        exponent += 1
    return exponent


def read_seeds(path, gp):
    rows = {int(a): set(values) for a, values in json.loads(path.read_text()).items()}
    assert all(pow(2, a, q) == q - 1 for a, values in rows.items() for q in values)
    primes = set().union(*rows.values())
    certify_primes(primes, gp)
    print("Certified seed divisors:", len(primes), flush=True)
    return rows


class PrimePowers:
    def __init__(self, cutoff, seeds, lifts=None, debt=None, exterior_limit=0):
        self.cutoff = cutoff
        self.seeds = seeds
        self.lifts = lifts
        self.debt = debt
        self.exterior_limit = lifts[0] if lifts else exterior_limit
        self.smallest = array("I", [0]) * (cutoff + 2)
        for p in range(2, isqrt(cutoff + 1) + 1):
            if not self.smallest[p]:
                for j in range(p*p, cutoff + 2, p):
                    if not self.smallest[j]:
                        self.smallest[j] = p
        self.primes = array("I", (p for p in range(2, cutoff + 1) if not self.smallest[p]))
        powers = list(self.primes)
        for p in self.primes:
            if p*p > cutoff:
                break
            value = p*p
            while value <= cutoff:
                powers.append(value)
                value *= p
        self.powers = array("I", sorted(powers))

    @lru_cache(100000)
    def factors(self, n):
        if n <= self.cutoff + 1:
            values = set()
            while n > 1:
                p = self.smallest[n] or n
                values.add(p)
                while n % p == 0:
                    n //= p
            return frozenset(values)
        values = set()
        if (n - 1) & (n - 2) == 0:
            values.update(self.seeds.get((n - 1).bit_length() - 1, ()))
        trial = min(1000 if n.bit_length() > 40 else self.cutoff, isqrt(n))
        for p in self.primes:
            if p > trial or p*p > n:
                break
            if n % p == 0:
                values.add(p)
                while n % p == 0:
                    n //= p
        if 1 < n <= self.cutoff**2:
            end = bisect_right(self.primes, isqrt(n))
            if not any(n % self.primes[i] == 0 for i in range(end)):
                values.add(n)
        return frozenset(values)

    @lru_cache(50000)
    def sole_base(self, n):
        if n < 2:
            return None
        if n <= self.cutoff + 1:
            p = self.smallest[n] or n
            while n % p == 0:
                n //= p
            return p if n == 1 else None
        factors = full_factors(n)
        return factors[0][0] if len(factors) == 1 else None


@lru_cache(16384)
def fermat_power(p):
    value = p
    while pow(2, p - 1, value*p) == 1:
        value *= p
    return value


def checked_lift_range(executable, limit):
    lines = check_output([str(executable), str(limit)], text=True).splitlines()
    status = lines[-1].split()
    assert len(status) == 3 and status[:2] == ["completed", str(limit)]
    assert int(status[2]) > 0
    exceptions = []
    for row in lines[:-1]:
        tag, value = row.split()
        p = int(value)
        assert tag == "lift" and 3 <= p <= limit and pow(2, p-1, p*p) == 1
        exceptions.append(fermat_power(p))
    return limit, max(exceptions, default=1)


def compulsory_options(need, upper):
    choices = {}
    for p, x in need.items():
        while x <= upper:
            choices[x] = p
            x *= p
    return choices


def smooth_choices(table, fixed, demands, need, lower, upper, binary_missing=False, other_free=0):
    choices = compulsory_options({p: x for p, x in need.items() if p != 2}, upper)
    # For a free power q, every prime of q+1 must have a different base.
    capacities = {p: valuation(x, p) + int(p == 2) - valuation(demands, p)
                  for p, x in fixed.items()}
    max_twos = (upper+1).bit_length()-1
    min_twos = 1
    if not binary_missing:
        max_twos = min(max_twos, capacities[2] - len(need) - other_free)
        if not other_free:
            min_twos = max(1, 1 + v2(fixed[2]) - v2(demands) - sum(v2(p+1) for p in need))
    bases = [(p, e) for p, e in capacities.items() if p != 2 and e]
    bases.extend((p, None) for p in sorted(need) if p != 2)

    def extend(index, successor):
        if index == len(bases):
            q = successor - 1
            if q >= lower and all(q % p for p in fixed) and all(q % p for p in need):
                base = table.sole_base(q)
                if base is not None and base not in fixed and base not in need:
                    choices[q] = base
            return
        p, maximum = bases[index]
        e = 0
        while successor <= upper + 1 and (maximum is None or e <= maximum):
            extend(index + 1, successor)
            successor *= p
            e += 1

    for e in range(min_twos, max_twos + 1):
        extend(0, 1 << e)
    return choices


def census(table, count, unfinished=None, initial=None, pivot_only=False, domains=None):
    """With domains, restrict each named full power to an inclusive interval.

    A pair (0, 0) forbids the base. None as upper bound allows all higher
    exponents. Required bases with positive lower bounds belong in initial.
    """
    stats = Counter()
    found = set()

    restricted = domains is not None
    limits = domains or {}
    banned = {p for p, (_, maximum) in limits.items() if maximum == 0}

    def permitted(p, x):
        lower_bound, upper_bound = limits.get(p, (1, None))
        return x >= lower_bound and (upper_bound is None or x <= upper_bound)

    def supported(value, bases):
        for p in bases:
            while value % p == 0:
                value //= p
        return value == 1

    def record(fixed):
        n = prod(fixed.values())
        assert len(fixed) == count + 1 and 2 in fixed
        assert all(table.sole_base(x) == p for p, x in fixed.items())
        assert prod(x+1 for x in fixed.values()) == 2*n
        found.add(n)

    def search(fixed, demands, product, missing, lower, slots, binary_floor=0):
        stats["states"] += 1
        if unfinished is not None and stats["states"] % 2000000 == 0:
            print("Visited", stats["states"], "unresolved", stats["unresolved"], flush=True)
        if banned & missing:
            return
        gap = 2*product - demands
        if gap <= 0:
            if not slots and not gap:
                record(fixed)
            return
        if not slots or len(missing) > slots:
            return
        if 2 in fixed and v2(demands) + slots > v2(fixed[2]) + 1:
            return
        if any(demands % (p*x*(2 if p == 2 else 1)) == 0 for p, x in fixed.items()):
            return
        ternary = fixed.get(3)
        paid_three = ternary is not None and demands % ternary == 0
        if paid_three and ((demands // ternary) * (-1)**slots - 2*(product // ternary)) % 3:
            return
        saturated = prod(p for p, x in fixed.items()
                         if demands % (x*(2 if p == 2 else 1)) == 0)
        free = slots - len(missing)
        remaining_demand = demands // gcd(2*product, demands)
        need = {}
        for p in missing:
            x = p ** max(1, valuation(remaining_demand, p))
            if restricted:
                if p == 2:
                    x = max(x, 1 << max(1, count-1, binary_floor))
                x = max(x, limits.get(p, (1, None))[0])
            while x < lower or paid_three and x % 3 == 2:
                x *= p
            if restricted and not permitted(p, x):
                return
            need[p] = x
        if demands * (lower+1)**free * prod(x+1 for x in need.values()) < (
                2*product * lower**free * prod(need.values())):
            return
        if restricted and free >= 2 and lower <= 1024:
            # The smallest admissible power of each different free base gives
            # a simultaneous upper bound on the remaining abundance.
            seen = fixed.keys() | missing
            weights = []
            stop = min(4096, table.cutoff)
            index = bisect_left(table.powers, lower)
            while index < len(table.powers) and len(weights) < free:
                x = table.powers[index]
                if x > stop:
                    break
                p = table.smallest[x] or x
                if p not in seen and permitted(p, x) and gcd(x+1, saturated) == 1:
                    weights.append(x)
                    seen.add(p)
                index += 1
            weights.extend([stop+1] * (free-len(weights)))
            numerator = demands * prod(x+1 for x in weights) * prod(x+1 for x in need.values())
            denominator = 2*product * prod(weights) * prod(need.values())
            if numerator < denominator:
                return
        upper = 2*product*slots // gap - 1
        if upper < lower:
            return

        def add(p, x, next_lower, extra=None, floor=binary_floor):
            if p in fixed or x < need.get(p, 0) or gcd(x+1, saturated) != 1:
                return
            if restricted and not permitted(p, x):
                return
            new_fixed = {**fixed, p: x}
            required = (missing | (table.factors(x+1) if extra is None else extra)) - new_fixed.keys()
            if restricted and (len(required) >= slots or banned & required):
                return
            search(new_fixed, demands*(x+1), product*x, required, next_lower, slots-1, floor)

        if restricted and free == 0:
            support = fixed.keys() | missing
            if supported(remaining_demand, support):
                for x, p in compulsory_options(need, upper).items():
                    if supported(x+1, support):
                        add(p, x, x+1, set())
            return
        if restricted and free == 1 and 2 in fixed and slots > 1 and upper <= table.cutoff:
            choices = smooth_choices(table, fixed, demands, need, lower, upper)
            for x, p in choices.items():
                add(p, x, x+1)
            return
        if restricted and 2 in missing and (free == 1 or free == 2 and 300 <= upper <= 10**12):
            known_twos = v2(demands) + sum(v2(p+1) for p in missing if p != 2)
            ceiling = known_twos + free * ((upper+2).bit_length()-1)
            for a in range(v2(need[2]), ceiling+1):
                add(2, 1 << a, lower)
            # A higher exponent requires one unnamed base above upper+1.
            # With one free base the least power must be compulsory and smooth
            # after incrementing. With two, a least free power must also be smooth.
            floor = max(binary_floor, ceiling+1)
            if free == 1:
                odd_need = {p: x for p, x in need.items() if p != 2}
                support = fixed.keys() | missing
                for x, p in compulsory_options(odd_need, upper).items():
                    if supported(x+1, support):
                        add(p, x, x+1, set(), floor)
            else:
                choices = smooth_choices(table, fixed, demands, need, lower, upper, binary_missing=True)
                for x, p in choices.items():
                    add(p, x, x+1, floor=floor)
            return

        if 2 in missing and free <= 1:
            known = (fixed.keys() | missing) - {2}
            h = v2(demands) + sum(v2(p+1) for p in missing if p != 2)
            c = prod(fermat_power(p) for p in known)
            for a in range(1, max(12, 2*h+2, 2*c.bit_length()) + 1):
                x = 1 << a
                if x < need[2] or gcd(x+1, saturated) != 1:
                    continue
                if not free or a > max(10, 2*h+2):
                    rest = x+1
                    for p in known:
                        while rest % p == 0:
                            rest //= p
                    if rest != 1:
                        continue
                add(2, x, lower)
            return
        if slots == 1:
            if demands % gap:
                return
            x = demands // gap
            if x < lower or gcd(x+1, saturated) != 1:
                return
            p = table.sole_base(x)
            if p is not None and p not in fixed and (not missing or p in missing):
                record({**fixed, p: x})
            return
        if not free:
            for x, p in sorted(compulsory_options(need, upper).items()):
                add(p, x, x+1)
            return
        unpaid, large = 1, 0
        if table.debt and free >= 2 and lower > table.cutoff and 2 in fixed:
            unpaid = remaining_demand
            for p in missing:
                while unpaid % p == 0:
                    unpaid //= p
            if unpaid > 1:
                fresh, large = table.debt.split(unpaid)
                if len(fresh) + large > free:
                    return
                if fresh:
                    stats["named debt prime"] += 1
                    search(fixed, demands, product, missing | fresh, lower, slots)
                    return
                beyond_upper = large if upper+1 <= table.debt.limit else 0
                if free >= 3:
                    parts = coprime_parts(unpaid,fixed)
                    if len(parts) > 1:
                        large = max(large,sum(table.debt.split(value)[1] for value in parts))
                        if large > free:
                            stats["coprime debts"] += 1
                            return
                    if upper+1 <= table.debt.limit:
                        beyond_upper = large
                    else:
                        for value in parts:
                            modulus = max((2 << v2(valuation(x,p)) for p,x in fixed.items()
                                           if (x+1) % value == 0),default=2)
                            factor = progression_divisor(value,modulus,table.debt.limit,upper+1)
                            if factor:
                                stats["progression debt prime"] += 1
                                search(fixed, demands, product, missing | {factor}, lower, slots)
                                return
                            if factor == 0:
                                beyond_upper += table.debt.split(value)[1]
                if beyond_upper:
                    if beyond_upper == free:
                        options = compulsory_options(need, upper)
                    elif beyond_upper + 1 == free:
                        options = smooth_choices(table, fixed, demands, need, lower, upper,
                                                 other_free=free-1)
                    else:
                        options = None
                    if options is not None:
                        stats["large debt support"] += 1
                        for x, p in sorted(options.items()):
                            add(p, x, x+1)
                        return
                if (free == 2 and large and upper+1 < (table.debt.limit+1)**2
                        and upper+1 <= 2048*table.debt.limit):
                    # In a non-smooth least successor there is just one other
                    # unknown prime r. If two primes divide the residual, the
                    # least full power must itself be a prime x paying once,
                    # and x+1 = h*r since r^2 > upper+1.
                    stats["two residual bases"] += 1
                    for x, p in smooth_choices(table, fixed, demands, need, lower, upper,
                                               other_free=1).items():
                        add(p, x, x+1)
                    single, pairs = pure_or_neighbor(unpaid, table.debt.limit, upper)
                    for r in single:
                        search(fixed, demands, product, missing | {r}, lower, slots)
                    for x, r in pairs:
                        if x >= lower:
                            add(x, x, x+1, {r})
                    return
        if (table.exterior_limit and lower > table.cutoff and 2 in fixed and free >= 2
                and missing and (upper + 1 > table.exterior_limit or free >= 3 or pivot_only)):
            bits = inherited_bit_bound(fixed, slots, 4000)
            choice = forced_exponents(fixed, missing, need, saturated, free, bits,
                                      max_weak=4, unpaid=unpaid, large_count=large,
                                      max_twos=v2(fixed[2])+2-v2(demands)-slots) if bits else None
            if choice is not None:
                p, powers = choice
                stats["required exterior power"] += 1
                for x, extra in powers:
                    add(p, x, lower, extra)
                return
        if pivot_only and lower > table.cutoff and 2 in fixed and free >= 2:
            if unfinished is None:
                raise ArithmeticError(("unresolved compulsory-power search", fixed, lower, upper, slots, missing))
            stats["unresolved"] += 1
            unfinished.write(json.dumps([fixed, sorted(missing), lower, upper, slots]) + "\n")
            unfinished.flush()
            return
        split_binary = lower > table.cutoff or (
            table.lifts and upper-lower >= 200000 and upper <= 10**12)
        if split_binary and free == 3 and 2 in missing and table.lifts:
            certified_limit, exceptional_power = table.lifts
            if upper + 1 <= certified_limit:
                h = v2(demands) + sum(v2(p+1) for p in missing if p != 2)
                log_bound = (upper+2).bit_length() - 1
                # One high-weight outside base is compulsory above this threshold.
                ceiling = h + 3*log_bound + 2
                known = (fixed.keys() | missing) - {2}
                available = [p for p in known if saturated % p]
                c = prod(fermat_power(p) for p in available) * max(upper+1, exceptional_power)**2
                # If the other two bases are small, all seed primes are known
                # or have certified Fermat lift. The whole seed divides c*a.
                length = c.bit_length()
                smooth_ceiling = length + length.bit_length() + 2
                assert (1 << smooth_ceiling) > c * smooth_ceiling
                ceiling = max(ceiling, smooth_ceiling)
                stats["three free before binary"] += 1
                for a in range(v2(need[2]), ceiling + 1):
                    add(2, 1 << a, lower)
                for x, p in sorted(smooth_choices(
                        table, fixed, demands, need, lower, upper, binary_missing=True).items()):
                    add(p, x, x+1)
                return
        if lower > table.cutoff and 2 in fixed and free == 2:
            h = v2(demands) + sum(v2(p+1) for p in missing)
            if v2(fixed[2]) + 1 > h + 2*((upper+2).bit_length()-1):
                stats["two free high binary"] += 1
                for x, p in sorted(smooth_choices(
                        table, fixed, demands, need, lower, upper, other_free=1).items()):
                    add(p, x, x+1)
                return
            if table.exterior_limit and upper + 1 <= table.exterior_limit:
                stats["one exterior successor divisor"] += 1
                for x, p in sorted(smooth_choices(
                        table, fixed, demands, need, lower, upper, other_free=1).items()):
                    add(p, x, x+1)
                for x, (p, r) in successor_choices(
                        fixed, demands, need, lower, upper, saturated).items():
                    add(p, x, x+1, {r})
                return
        if (lower > table.cutoff and 2 in fixed and free >= 3 and table.exterior_limit
                and upper + 1 <= table.exterior_limit):
            stats["bounded exterior powers"] += 1
            for x, p, extra in bounded_successors(fixed, missing, lower, upper, saturated, free):
                add(p, x, x+1, extra)
            return
        if split_binary and 2 in missing and free == 2:
            # If both free bases are at most upper+1, their combined binary
            # contribution is at most twice floor(log2(upper+2)).
            h = v2(demands) + sum(v2(p+1) for p in missing if p != 2)
            ceiling = h + 2*((upper+2).bit_length()-1)
            stats["two free before binary"] += 1
            for a in range(v2(need[2]), ceiling+1):
                add(2, 1 << a, lower)
            # Above this ceiling, one free base exceeds upper+1. Any least
            # free power then has a successor supported on the known bases.
            for x, p in sorted(smooth_choices(
                    table, fixed, demands, need, lower, upper, binary_missing=True).items()):
                add(p, x, x+1)
            return
        if lower > table.cutoff or free == 1 and 2 in fixed and upper > table.cutoff:
            if 2 not in fixed or free != 1:
                if unfinished is None:
                    raise ArithmeticError(("unresolved exterior", fixed, lower, upper, slots, missing))
                stats["unresolved"] += 1
                unfinished.write(json.dumps([fixed, sorted(missing), lower, upper, slots]) + "\n")
                unfinished.flush()
                return
            stats["smooth exterior"] += 1
            for x, p in sorted(smooth_choices(table, fixed, demands, need, lower, upper).items()):
                add(p, x, x+1)
            return
        start = bisect_left(table.powers, lower)
        stop = bisect_right(table.powers, upper)
        for i in range(start, stop):
            x = table.powers[i]
            add(table.smallest[x] or x, x, x+1)
        if upper > table.cutoff:
            search(fixed, demands, product, missing, table.cutoff+1, slots)

    if initial is None:
        search({}, 1, 1, {2}, 2, count+1)
    else:
        fixed, missing, lower = initial
        search(fixed, prod(x+1 for x in fixed.values()), prod(fixed.values()),
               missing, lower, count+1-len(fixed))
    return found, stats


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--gp", default="gp")
    parser.add_argument("--seeds", type=Path, default=Path("component-seed-witnesses.json"))
    parser.add_argument("--cutoff", type=int, default=5000000)
    parser.add_argument("--lift-checker", type=Path,
                        help="Compiled fermat_lifts.cpp, enabling the three-free-base split.")
    parser.add_argument("--exterior-limit", type=int, default=125000000)
    parser.add_argument("--frontier", type=Path, help="Save unresolved states in an exploratory run.")
    parser.add_argument("counts", nargs="*", type=int, default=list(range(1, 11)))
    args = parser.parse_args()
    if not __debug__ or args.cutoff < 1000 or any(k < 1 for k in args.counts):
        raise ValueError("Enable assertions and select positive odd component counts.")
    lifts = checked_lift_range(args.lift_checker.resolve(), args.exterior_limit) if args.lift_checker else None
    table = PrimePowers(args.cutoff, read_seeds(args.seeds, args.gp), lifts)
    known = {1: {6}, 2: {60, 90}, 4: {87360}}
    for count in args.counts:
        if args.frontier is None:
            found, stats = census(table, count)
        else:
            with args.frontier.with_suffix(f".{count}.jsonl").open("w") as frontier:
                found, stats = census(table, count, frontier)
        print(count, sorted(found), dict(stats), flush=True)
        if count <= 10 and not stats["unresolved"]:
            assert found == known.get(count, set())
