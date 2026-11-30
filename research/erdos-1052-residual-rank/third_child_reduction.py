"""Check the remaining candidate shifts after 19 and 79."""
from argparse import ArgumentParser
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path

from small_child_reduction import classify, relaxed_base
from terminal_second_reduction import SCHEDULE


def verify(binary):
    rows = {
        19: {1: 10, 3: 8, 5: 31, 21: 15, 41: 15, 49: 15},
        79: {1: 24, 3: 13, 7: 11, 15: 11, 43: 11, 57: 11},
    }
    for z, shifts in rows.items():
        maximum = 81 if z == 19 else 59
        assert set(shifts) == {j for j in range(1, maximum + 1, 2) if relaxed_base(2**j*z-1)}
        for j, ordinary_k in shifts.items():
            w = 2**j*z-1
            arguments = dict(second=z, after_second=w)
            assert classify(binary, 0, 5, ordinary_k+15, ordinary_k, **arguments)
            bound = 2**ordinary_k+4
            assert Fraction(1, bound) - Fraction(1, 2**207) > Fraction(1, bound+1)
            if w in (157, 607):
                continue
            pending = [d for d in range(5, bound+1, 2) if gcd(d, 15*z)==1 and d != w]
            for height, k in (*SCHEDULE, (112, 96)):
                m = (isqrt(8*k+1)-1)//2
                pending = [d for d in pending if
                           2*((2**(k-1)+1)*d**m+1) >= 2**207
                           or not classify(binary, d, 5, height, k, **arguments)]
                if not pending:
                    break
            assert not pending, (z, j, pending)
            print(f'Excluded z={z}, j={j}, w={w} at height {height} or earlier.', flush=True)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    assert __debug__
    verify(parser.parse_args().binary.resolve())
