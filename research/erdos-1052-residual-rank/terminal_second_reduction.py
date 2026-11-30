"""Exclude the two terminal ordinary prefixes through 5 under the 2^-207 hypothesis."""
from argparse import ArgumentParser
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path

from small_child_reduction import classify, relaxed_base


SCHEDULE = ((19, 12), (26, 18), (39, 29), (55, 42), (79, 66), (101, 86))


def verify(binary):
    for z, ordinary_k, maximum_k, paid in ((19, 15, 86, 5), (79, 11, 66, 7)):
        assert classify(binary, 0, 5, ordinary_k + 15, ordinary_k, terminal=True, second=z)
        bound = 2**ordinary_k + 4
        virtual_loss = Fraction(1, 2**207) + Fraction(1, 2**(maximum_k + 1))
        assert Fraction(1, bound) - virtual_loss > Fraction(1, bound + 1)
        assert virtual_loss <= Fraction(1, 2**maximum_k)
        pending = [d for d in range(5, bound + 1, 2) if gcd(d, 15) == 1 and d != z]
        checked = len(pending)
        for height, k in SCHEDULE:
            remaining = []
            births = (isqrt(8*k+1) - 1) // 2
            assert births*(births+1)//2 <= k < (births+1)*(births+2)//2
            for d in pending:
                if classify(binary, d, 5, height, k, terminal=True, second=z):
                    # For a < k the rational-denominator bound replaces this graph row.
                    assert 2*((2**(k-1)+1)*d**births+1) < 2**207, (z, k, d)
                else:
                    remaining.append(d)
            pending = remaining
            print(f'z={z}, height={height}, k={k}, remaining={len(pending)}', flush=True)
            if not pending:
                break
        assert not pending and k == maximum_k
        # Small a pays for the three fixed births. At large a the virtual
        # deletion forces 2^j*z < 2^(maximum_k+1).
        possible = [j for j in range(1, maximum_k+2, 2)
                    if j+paid <= maximum_k or 2**j*z < 2**(maximum_k+1)]
        assert possible[-1] == {19: 81, 79: 59}[z]
        powers = [j for j in possible if relaxed_base(2**j*z-1)]
        print(f'z={z}, {checked} missing values excluded, possible child shifts={powers}', flush=True)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    assert __debug__
    verify(parser.parse_args().binary.resolve())
