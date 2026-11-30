"""Exact forest bounds when the binary exponent is twice an odd number."""
from fractions import Fraction as F
from pathlib import Path
from sys import argv

from large_three_registers import closes, terminal_five_gap
from small_two_registers import W, excludes, forest, log_interval


def gap(binary, paths, absent, h, k, min_a, cut=F(0), cap3=None, exact_a=None):
    rows, lo, hi = forest(3**90, paths, h, absent=absent)
    loss = F(2, 2**k-2) + cut
    if exact_a is None:
        loss += F(1, 2**min_a)
        budget = sum(row[4] for row in rows)
    else:
        low_seed, high_seed = log_interval(2**exact_a)
        lo -= high_seed
        hi -= low_seed
        budget = exact_a+1-sum(((q+1) & -(q+1)).bit_length()-1
                               for path in paths for q in path)
    assert budget < 2**30 and sum(row[3] for row in rows)+max(0, hi) < 2**125
    assert excludes(binary, rows, lo-W*loss, hi, budget,
                    len(rows) if cap3 is None else cap3, 0), (paths, absent, h, k, exact_a)


def replay(binary):
    # No 3, then full 3 with or without its terminal child 5.
    gap(binary, (), (), 18, 3, 10, cap3=0)
    gap(binary, ((3, 5),), (), 18, 10, 10, cap3=0)
    gap(binary, ((3,),), (5,), 40, 23, 30, cap3=1)
    for a, k in ((10,6), (14,7), (18,12), (22,15), (26,17)):
        gap(binary, ((3,),), (5,), 40, k, 10, cap3=1, exact_a=a)
    # B=2 is decided by the missing predecessor of 9. For B>=3:
    gap(binary, (), (5,), 26, 7, 10, cut=F(2, 3**3-1))
    gap(binary, ((7,27), (5,)), (), 26, 7, 10)
    gap(binary, ((5,),), (), 26, 7, 10, cut=F(1,3**4))
    # 5 absent allows other powers of 5 without a terminal restriction.
    gap(binary, (), (5,), 18, 4, 13, cut=F(2, 3**7-1))
    terminal_five_gap()
    for d in (27,31):
        assert closes(binary, d, ((5,),), heights=(17,)) == 17
    gap(binary, (), (), 80, 71, 200, cut=F(1, 2**199))
    print('Verified the uniform parity bounds and the single remaining missing value 9.')


if __name__ == '__main__':
    assert __debug__
    replay(Path(argv[1]).resolve())
