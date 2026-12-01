"""Check the divisor-block obstruction and the predecessors of the known numbers."""

from fractions import Fraction
from math import prod
from forest_weight_gap import KNOWN, factors


def strip_three(n):
    while n % 3 == 0:
        n //= 3
    return n


def run(limit):
    cyclotomic = {}
    composites = 0
    for d in range(1, limit+1, 2):
        divisors = [h for h in range(1,d+1,2) if d % h == 0]
        seed = (1 << d)+1
        old = prod(cyclotomic[h] for h in divisors[:-1])
        assert seed % old == 0
        value = seed // old
        assert value > 1
        cyclotomic[d] = value
        assert (value % 3 == 0) == (strip_three(d) == 1)
        assert value % 9 != 0
        assert (strip_three(value) == 1) == (d in (1,3))
        parts = factors(d)
        if d <= 1 or d == 9 or parts == [d]:
            continue
        lower = next((p for p in parts if p != 3), 9)
        first = (1 << lower)+1
        assert lower < d and seed % first == 0
        second = seed // first
        assert min(strip_three(first), strip_three(second)) > 1
        assert strip_three(first)*strip_three(second) == strip_three(seed)
        composites += 1

    transfers = []
    for n, a, _ in KNOWN:
        for delta in (1,2):
            b = a+delta
            seed = (1 << b)+1
            divisor = (1 << delta)-1
            if seed % divisor:
                continue
            q = seed // divisor
            if q < 3 or n % q == 0 or factors(q) != [q]:
                continue
            assert Fraction(2**a+1, 2**a) == Fraction(seed,2**b)*Fraction(q+1,q)
            transfers.append((n,(n << delta)*q))
    assert transfers == [(6,60)]
    print("Odd cyclotomic blocks checked:", len(cyclotomic))
    print("Odd composite exponents with two nonternary blocks:", composites)
    print("Single-simple-prime expansions from all five known numbers:", transfers)


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Enable assertions.")
    run(2000)
