"""Classify prescribed odd powerful parts from 626 through 20,000."""
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO

from core_cases import fixed_seed
from core_frontier import fac, run
from rank_classify import seeds

LIMITS = [23, 63, 127, 511] + [2000 * 4**i for i in range(27)]


def check(c, **kwargs):
    with redirect_stdout(StringIO()):
        remaining = run(c, LIMITS, amin=100, focused=True, **kwargs)
    assert not remaining, (c, kwargs, remaining[:1])


def verify():
    cores = [c for c in range(627, 20001, 2) if min(Counter(fac(c)).values()) >= 2]
    assert len(cores) == 87
    tables = seeds() | seeds(True)
    for c in cores:
        assert not any(fixed_seed(a, tables[a], c) for a in range(1, 100)), c
        if c != 2187:
            check(c)
    print('All other 86 cores excluded at every binary exponent.', flush=True)
    exchange_core = 3**7 * 5**2 * 7**2
    assert not any(fixed_seed(a, tables[a], exchange_core) for a in range(1, 100))
    check(exchange_core)
    print('Excluded the exchange core', exchange_core, flush=True)
    for r in (5, 17, 257):
        check(2187, seed_roots=(r,))
        print('Excluded core 2187 when the binary seed contains', r, flush=True)


if __name__ == '__main__':
    verify()
