"""Replay the terminal alternatives in the unbounded 3-exponent branch."""
from argparse import ArgumentParser
from math import gcd
from pathlib import Path

from large_fermat_paths import stops
from five_even_case import LOW_SEEDS, certify_prime
from large_three_registers import closes
from missing_factor_paths import choices
from small_missing_census import SURVIVORS


def replay(binary):
    counts = []
    for k, p in sorted(LOW_SEEDS.items()):
        certify_prime(p)
        assert pow(2, 1 << k, p) == p-1 and p & (p+1)
        cases = list(stops(p))
        counts.append(len(cases))
        for e, d, path in cases:
            assert d > 3
            if d == 9:
                assert (k, e, path) == (2, 1, (17,))
                continue
            if gcd(d, 35) != 1 or (d < 8192 and d not in SURVIVORS):
                continue
            if d in (102721, 22796289):
                assert not list(choices(d, d.bit_length()))
                continue
            assert closes(binary, d, (path,)), (k, p, e, d)
        print(k, p, len(cases), 'terminal alternatives checked', flush=True)
    assert counts == [19, 9, 4, 9, 5, 1, 1, 3, 2, 4, 5, 1]


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('binary', type=Path)
    args = ap.parse_args()
    assert __debug__
    replay(args.binary.resolve())
