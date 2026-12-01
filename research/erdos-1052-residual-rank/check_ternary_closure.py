"""Verify divisor paths for odd parts of the form 3^e times a squarefree factor."""

import argparse
import json
import subprocess
from fractions import Fraction
from itertools import combinations_with_replacement
from math import isqrt, prod
from pathlib import Path

# In each example m = 3^e times the product of the listed simple primes.
EXAMPLES = {
    1: (),
    2: (5,),
    3: (7,),
    4: (7, 41),
    5: (31, 61),
    7: (23, 137, 547),
    11: (7, 17, 67, 83, 331, 661),
    13: (5, 7, 13, 17, 19, 103, 617, 398581),
    19: (5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917),
}
UNDECIDED = {764, 877, 914, 953, 983}


def verify_path(exponent, path, square, primes):
    assert path
    previous = None
    for i, p in enumerate(path):
        assert isinstance(p, int) and p > 3
        primes.add(p)
        modulus = p * p if square and i == len(path) - 1 else p
        if previous is None:
            assert pow(3, exponent, modulus) == modulus - 1
        else:
            assert (previous + 1) % modulus == 0
        previous = p


def verify_records(records, primes):
    excluded = set()
    for exponent, record in sorted((int(key), value) for key, value in records.items()):
        assert exponent > 0
        if set(record) == {"inherits"}:
            source = record["inherits"]
            assert source in excluded and exponent % source == 0 and (exponent // source) % 2 == 1
        elif set(record) == {"square"}:
            verify_path(exponent, record["square"], True, primes)
        else:
            assert set(record) == {"fork"}
            first, second = record["fork"]
            verify_path(exponent, first, False, primes)
            verify_path(exponent, second, False, primes)
            assert first[-1] == second[-1]
            # None denotes the seed numerator and cannot equal a simple prime.
            first_parent = first[-2] if len(first) > 1 else None
            second_parent = second[-2] if len(second) > 1 else None
            assert first_parent != second_parent
        excluded.add(exponent)
    return excluded


def certify_primes(primes, gp):
    program = [f'if(!isprime({p}), error("composite prime witness"))' for p in sorted(primes)]
    program.append('print("PRIMES_OK")')
    result = subprocess.run([gp, "-q", "-f", "-s", "128M"], input="\n".join(program) + "\n",
                            text=True, capture_output=True, check=True)
    assert result.stdout.strip() == "PRIMES_OK" and not result.stderr.strip(), result.stderr


def check_consequences(excluded):
    assert not (excluded & EXAMPLES.keys())
    small = set(range(1, 1001))
    assert small - excluded - EXAMPLES.keys() == UNDECIDED
    print("Through 1000:", len(small & excluded), "excluded,", len(EXAMPLES),
          "closed examples, unresolved", sorted(UNDECIDED))
    allowed = {3, 5, 7, 11, 13, 19}
    assert all(p * q in excluded for p, q in combinations_with_replacement(allowed, 2))
    odd_primes = [p for p in range(3, 1001, 2) if all(p % d for d in range(3, isqrt(p) + 1, 2))]
    surviving_density = Fraction(0)
    for t, cutoff in ((0, 877), (1, 457), (2, 191)):
        scale = 1 << t
        exceptions = allowed if t == 0 else set()
        assert min(p for p in odd_primes if p not in exceptions and scale * p not in excluded) == cutoff
        sieved = [p for p in odd_primes if scale * p in excluded or p in exceptions]
        # An odd multiple can contain at most one factor from the six exceptions,
        # counted with multiplicity, in the odd-exponent class.
        density = prod(Fraction(p - 1, p) for p in sieved)
        density *= 1 + sum(Fraction(1, p) for p in exceptions)
        surviving_density += density / (2 * scale)
        print("At v2(e) =", t, "the first unclassified odd prime divisor is", cutoff)
    powers = sorted(e.bit_length() - 1 for e in excluded if e & (e - 1) == 0)
    assert set(range(3, 12)) <= set(powers)
    # The geometric tail over t >= 3 has total density 1/8.
    surviving_density += Fraction(1, 8) - sum(Fraction(1, 2 << t) for t in powers if t >= 3)
    eliminated = 1 - surviving_density
    print("Excluded two-adic valuations:", powers)
    print("Lower bound on density excluded, rounded down:", int(10000 * eliminated) / 100, "percent")


def verify(path, gp):
    primes = set()
    excluded = verify_records(json.loads(path.read_text()), primes)
    for e, support in EXAMPLES.items():
        assert len(support) == len(set(support)) and all(p > 3 for p in support)
        primes.update(support)
        m = 3**e * prod(support)
        sigma = (3**e + 1) * prod(p + 1 for p in support)
        assert m % (sigma // (sigma & -sigma)) == 0
    certify_primes(primes, gp)
    print(len(primes), "distinct primes proved by PARI")
    check_consequences(excluded)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--gp", default="gp")
    args = parser.parse_args()
    if not __debug__:
        raise ValueError("Enable Python assertions.")
    verify(args.certificate, args.gp)
