"""Verify the finite inequalities and binary word checks for recurring dyadic chains."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt, lcm, prod
from pathlib import Path
import json
import subprocess


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def small_prime_factors(n):
    factors = []
    for p in range(2, isqrt(n) + 1):
        if n % p:
            continue
        factors.append(p)
        while n % p == 0:
            n //= p
    if n > 1:
        factors.append(n)
    return factors


def word_counts(first_gap, last):
    """Count length-k binary strings whose internal gaps are first_gap mod 4."""
    ends_in_one = [0] * (last + 1)
    totals = [1]
    for k in range(1, last + 1):
        ends_in_one[k] = 1 + sum(ends_in_one[k - gap] for gap in range(first_gap, k, 4))
        totals.append(totals[-1] + ends_in_one[k])
    return totals


def admissible_prefixes(size, first_gap, length):
    """Enumerate possible numerators of fractions with the prescribed prefix language."""
    def walk(depth, prefix, last_one):
        unit = 1 << depth
        lower = max(1, (size * prefix + unit - 1) // unit)
        upper = (size * (prefix + 1) - 1) // unit
        if lower > upper:
            return
        if depth == length:
            require(lower == upper, 'prefix does not isolate one numerator')
            yield lower
            return
        yield from walk(depth + 1, 2 * prefix, last_one)
        if last_one is None or (depth - last_one) % 4 == first_gap:
            yield from walk(depth + 1, 2 * prefix + 1, depth)
    return walk(0, 0, None)


def gaps_ok(number, size, bits, first_gap):
    binary = format((number << bits) // size, f'0{bits}b')
    ones = [i for i, digit in enumerate(binary) if digit == '1']
    return all((b - a) % 4 == first_gap for a, b in zip(ones, ones[1:]))


def exact_order(span, modulus):
    require(pow(2, span, modulus) == 1, ('order does not divide span', span, modulus))
    return all(pow(2, span // p, modulus) != 1 for p in small_prime_factors(span))


def check_last_denominator(span, bound, first_gap):
    prefix_count = long_count = 0
    for r in admissible_prefixes(bound, first_gap, bound.bit_length()):
        prefix_count += 1
        if not gaps_ok(r, bound, 75, first_gap):
            continue
        long_count += 1
        d = bound // gcd(r, bound)
        require(not exact_order(span, d), ('unresolved periodic word', span, r, bound))
    return prefix_count, long_count


def check_all_spans():
    special = {1093: 364, 3511: 1755}
    for p, order in special.items():
        require(small_prime_factors(p) == [p], ('composite', p))
        require(exact_order(order, p), ('base-two order', p))
        require(pow(2, p-1, p**2) == 1 and pow(2, p-1, p**3) != 1, ('multiplicity', p))
    cases = [(p, order) for p, order in special.items()]
    cases.append((prod(special), lcm(*special.values())))
    residue_pairs = []
    for first_gap in (1, 3):
        counts = word_counts(first_gap, 90)
        for weight, minimum_span in cases:
            choices = [(Fraction(count * 2**k, 2**k - count * weight), k)
                       for k, count in enumerate(counts) if count * weight < 2**k]
            cutoff, k = min(choices)
            candidates = 0
            for s in range(minimum_span, int(cutoff) + 1, minimum_span):
                denominator = weight * gcd(s, pow(2, s, s) - 1)
                require(pow(2, s, denominator) == 1, ('invalid common denominator', s))
                if any(s > count * ((denominator + 2**j - 1) // 2**j)
                       for j, count in enumerate(counts)):
                    continue
                if not exact_order(s, denominator):
                    continue
                candidates += 1
                result = check_last_denominator(s, denominator, first_gap)
                residue_pairs.append((s, denominator, *result))
            print(f'gaps {first_gap} mod 4, W={weight}, width {k}, span <= {int(cutoff)}, '
                  f'{candidates} denominator checks')
    require(sorted(residue_pairs) == [(1092, 298389, 998, 42), (49140, 47143970055, 284111, 42)],
            ('denominator check totals', residue_pairs))
    print('Every remaining 75-bit prefix has a shorter true period.')


def check_finite_spans(gp):
    """Prove primality of the factor lists and reconstruct every 2^s-1."""
    rows = json.loads(Path(__file__).with_name('period-span-cyclotomic-factors.json').read_text())
    require(len(rows) == 1212, 'wrong span range')
    factors = {p for row in rows for p in row}
    program = 'default(parisizemax,500000000);\n' + '\n'.join(f'print(isprime({p}));' for p in sorted(factors))
    audit = subprocess.run([gp, '-fq', '-s', '64M'], input=program + '\n', text=True,
                           capture_output=True, check=True)
    require(audit.stdout.splitlines() == ['1'] * len(factors), 'incomplete primality proof')
    exceptional = []
    for s in range(1, len(rows) + 1):
        ff = Counter(p for j in range(1, s+1) if s % j == 0 for p in rows[j-1])
        n = 2**s - 1
        require(prod(p**e for p, e in ff.items()) == n, ('wrong factor product', s))
        extra = n // prod(ff)
        if s % extra:
            exceptional.append((s, extra))
    require(exceptional == [(364,1093), (728,1093), (1092,298389)], exceptional)
    # At every exceptional span, test each rotation orbit of each possible
    # fractional numerator. Periodic avoidance modulo three forces all gaps odd.
    counts = []
    for s, extra in exceptional:
        seen = bytearray(extra)
        necklaces = 0
        for first in range(1, extra):
            if seen[first]:
                continue
            r = first
            digits = []
            while not seen[r]:
                seen[r] = 1
                bit, r = divmod(2*r, extra)
                digits.append(bit)
            require(r == first, ('incomplete orbit', first, extra))
            if len(digits) != s:
                continue
            necklaces += 1
            ones = [j for j, digit in enumerate(digits) if digit]
            require(any((b-a) % 2 == 0 for a,b in zip(ones, ones[1:]+[ones[0]+s])),
                    ('surviving cyclic gaps', first, extra))
        counts.append(necklaces)
    require(counts == [3,0,270], ('primitive orbit counts', counts))
    print(f'Proved {len(factors)} distinct primes and all {len(rows)} products. '
          'The three exceptional spans contribute 3, 0 and 270 primitive orbits; all fail modulo 3.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--gp', help='also check all spans through 1212 using this PARI/GP binary')
    args = parser.parse_args()
    check_all_spans()
    if args.gp:
        check_finite_spans(args.gp)
