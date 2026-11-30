"""Check prime-power missing values and the abundance gap at a terminal 5."""
from argparse import ArgumentParser
from fractions import Fraction
from math import isqrt
from pathlib import Path

from small_two_registers import W, excludes, forest


HEIGHTS = (17, 26, 36, 47, 60, 76, 93, 110, 126, 140)
UNRESOLVED_POWERS = {2, 3, 5, 7, 9, 13}


def closes(binary, d, paths=(), cap_d=None, heights=HEIGHTS, absent=()):
    # In the unbounded-exponent case both the seed and 3^B exceed the cutoff.
    for height in heights:
        rows, lower, upper = forest(d, paths, height, absent=absent)
        budget = sum(row[4] for row in rows)
        assert budget < 2**30
        assert sum(row[3] for row in rows) + max(0, upper) < 2**126
        if excludes(binary, rows, lower - Fraction(W, 2**200), upper, budget,
                    len(rows), len(rows) if cap_d is None else cap_d):
            return height
    return None


def terminal_five_gap():
    # The dummy root has no births below the cutoff.  The existing routine
    # still charges its extra tail, which only weakens the lower bound.
    rows, lower, _ = forest(3**48, ((5,),), 26)
    upper_paths = [0] * len(rows)
    for i in reversed(range(len(rows))):
        parent, _, _, upper, _, _ = rows[i]
        upper_paths[i] += upper
        if parent >= 0:
            upper_paths[parent] = max(upper_paths[parent], upper_paths[i])
    upper_forest = sum(v for v, row in zip(upper_paths, rows) if row[0] == -1)
    gap = (lower - upper_forest) / W
    assert gap > Fraction(32428, 10**6)
    # At most one missing full 3-component was deleted from the retained forest.
    # With lost birth weight <=1/64 the removed log is at most log(32/31).
    x = Fraction(1, 31)
    assert Fraction(1, 2**13) + Fraction(1, 3**7) + x-x*x/2+x**3/3 < gap
    print('Checked the 1/64 birth-weight bound for B >= 7, a >= 13.', flush=True)


def prime(p):
    return p >= 2 and all(p % q for q in range(2, isqrt(p) + 1))


def replay(binary):
    terminal_five_gap()
    assert 3**47 < 2**75 < 3**48
    heights = {4: 126, 6: 110, 8: 110, 10: 110, 11: 110, 12: 110,
               14: 110, 15: 110, 16: 93, 17: 93, 18: 76, 19: 93,
               20: 93, 21: 110, 22: 93, 23: 93, 24: 93, 25: 110,
               26: 110, 27: 93, 28: 76, 29: 93, 30: 76, 31: 110,
               32: 93, 33: 76, 34: 76, 35: 93, 36: 93, 37: 76,
               38: 76, 39: 76, 40: 76, 41: 76, 42: 76, 43: 93,
               44: 76, 45: 76, 46: 76, 47: 76}
    assert set(heights) == set(range(2, 48)) - UNRESOLVED_POWERS
    for exponent, height in heights.items():
        assert closes(binary, 3**exponent, heights=(height,)) == height, (exponent, height)
    print('Excluded 40 of 46 powers at every surviving binary exponent.', flush=True)

    # The largest prime of the form 2*3^h-1 in the remaining list is 4373.
    alternatives = [2*3**h-1 for h in UNRESOLVED_POWERS]
    assert sorted(n for n in alternatives if prime(n)) == [17, 53, 4373]
    residue = (2**410 + 1) % 10169**2
    assert prime(10169) and residue > 0 and residue % 10169 == 0
    assert (2**10 + 1) == 5**2 * 41
    assert 10169 > 4373 and 10169 % 3 == 41 % 3 == 5 % 3 == 2
    for h in sorted(UNRESOLVED_POWERS - {2}):
        assert closes(binary, 3**h, ((5,),), heights=(17,)) == 17
    print('Excluded all five odd exponents h when the binary exponent is even.', flush=True)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('--three-powers', action='store_true')
    parser.add_argument('--breadth', action='store_true')
    parser.add_argument('--limit', type=int, default=256)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    binary = args.binary.resolve()
    if args.replay:
        if not __debug__:
            raise RuntimeError('Replay requires assertion checks.')
        replay(binary)
    else:
        choices = [3**e for e in range(2, 48)] if args.three_powers else range(5, args.limit, 2)
        if args.breadth:
            remaining = list(choices)
            for height in HEIGHTS[:5]:
                tested = len(remaining)
                remaining = [d for d in remaining if not closes(binary, d, heights=(height,))]
                print('height', height, 'tested', tested, 'remaining', len(remaining),
                      remaining, flush=True)
        else:
            for d in choices:
                print(d, closes(binary, d), flush=True)
