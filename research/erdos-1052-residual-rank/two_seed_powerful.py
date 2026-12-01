"""Exhaust up to two simple seed primes at powerful odd cores through one trillion."""

from collections import Counter
from itertools import combinations_with_replacement
from math import gcd, prod

from single_seed_powerful import LIMIT, completion, cores, factor


def layers(limit):
    for s in range(1, (limit - 1).bit_length()):
        odd = s // (s & -s)
        if odd == 1:
            continue
        least = factor(odd)[0][0]
        choices = [q for q in range(3, least + 1, 2) if factor(q) == ((q, 1),)]
        for p, r in combinations_with_replacement(choices, 2):
            a = s * p * r
            first, middle, seed = (1 << s) + 1, (1 << (s * p)) + 1, (1 << a) + 1
            blocks = (first, middle // first, seed // middle)
            assert prod(blocks) == seed
            obligations = []
            for block in blocks:
                if block <= limit:
                    required = tuple((q, max(2, e)) for q, e in factor(block))
                    if prod(q**e for q, e in required) <= limit:
                        obligations.append(required)
            if obligations:
                yield a, blocks, obligations


def possible(blocks, c):
    unused = c
    residuals = []
    for block in blocks:
        shared = gcd(block, unused)
        unused //= shared
        rest = block // shared
        if gcd(rest, c) > 1:
            return False
        if rest > 1:
            residuals.append(rest)
    if len(residuals) <= 1:
        return True
    if len(residuals) == 3 or residuals[0] == residuals[1]:
        return False
    return all(n == b or pow(b, n - 1, n) == 1 for n in residuals for b in (2, 3, 5))


def run():
    checked = Counter()
    exact = Counter()
    matches = set()
    for a, c, answer in ((1, 1, 6), (1, 9, 90), (2, 1, 60), (6, 1, 87360),
                         (18, 625, 146361946186458562560000)):
        assert completion(a, factor((1 << a) + 1), factor(c)) == answer
    for a, blocks, obligations in sorted(layers(LIMIT)):
        assert a not in checked
        tested = set()
        seed = None
        for required in obligations:
            for powers in cores(required, 1, LIMIT):
                c = prod(q**e for q, e in powers)
                if c in tested:
                    continue
                tested.add(c)
                if not possible(blocks, c):
                    continue
                if seed is None:
                    seed = factor((1 << a) + 1)
                fixed = dict(powers)
                if any(e > fixed.get(q, 1) for q, e in seed):
                    continue
                if sum(q not in fixed for q, _ in seed) > 2:
                    continue
                exact[a] += 1
                n = completion(a, seed, powers)
                if n is not None:
                    matches.add(n)
        checked[a] = len(tested)
        if seed is not None:
            print(a, checked[a], exact[a], sorted(matches), flush=True)
    print("Exponents", len(checked), "core/exponent pairs", sum(checked.values()),
          "exact completions tried", sum(exact.values()), "solutions", sorted(matches), flush=True)
    assert len(checked) == 99 and sum(checked.values()) == 588088
    assert exact == {27: 116919, 45: 1521, 54: 4, 63: 322, 117: 3}
    assert not matches


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Enable assertions.")
    run()
