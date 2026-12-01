"""Exact valuation prices for the 13-prime cases, including the parity of simple-three suppliers."""
from itertools import product
from pathlib import Path
import json

from twelve_prime_abundance import BINS, bound


def cases(e, prices):
    initial = (e, e) if e in (1, 2) else (e, 0)
    survived = []
    for tail in product(BINS, repeat=4):
        row = (initial, *tail)
        for denominators in prices:
            if any(d and lo and not hi for d, (lo, hi) in zip(denominators, row)):
                continue
            if bound(row, denominators, count=13) < 2:
                break
        else:
            survived.append(row)
    print('Ternary range', initial, 'examined', len(BINS)**4, 'surviving', len(survived), flush=True)
    return survived


def verify():
    prices = json.loads(Path('thirteen-abundance-prices.json').read_text())
    answer = {}
    for e, length in ((1, 27), (2, 2), (3, 8)):
        answer[e] = cases(e, prices[str(e)])
        assert len(answer[e]) <= length
    return answer


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    for k, rows in verify().items():
        print(k, rows, flush=True)
