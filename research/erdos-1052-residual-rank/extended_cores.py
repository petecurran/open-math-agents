"""Classify prescribed odd powerful parts from 626 through 20,000."""
from collections import Counter
from contextlib import redirect_stdout
import sys
from io import StringIO

from core_cases import fixed_seed
from core_frontier import fac, run
from rank_classify import seeds

LIMITS = [23, 63, 127, 511] + [2000 * 4**i for i in range(27)]


def check(c, limits=LIMITS, **kwargs):
    with redirect_stdout(StringIO()):
        remaining = run(c, limits, amin=100, focused=True, **kwargs)
    assert not remaining, (c, kwargs, remaining[:1])


FAR_LIMITS = [23, 63, 127, 511] + [2000 * 4**i for i in range(34)]


def verify_old_range():
    cores = [c for c in range(627, 20001, 2) if min(Counter(fac(c)).values()) >= 2]
    assert len(cores) == 87
    tables = seeds() | seeds(True)
    for c in cores:
        if c != 2187:
            assert not any(fixed_seed(a, tables[a], c) for a in range(1, 100)), c
            check(c)
    print('All other 86 cores excluded at every binary exponent.', flush=True)
    exchange_core = 3**7 * 5**2 * 7**2
    assert not any(fixed_seed(a, tables[a], exchange_core) for a in range(1, 100))
    check(exchange_core)
    print('Excluded the exchange core', exchange_core, flush=True)


def verify_core(c):
    assert c in (2187, 264627, 7960923)
    tables = seeds() | seeds(True)
    assert not any(fixed_seed(a, tables[a], c) for a in range(1, 100))
    print(c, 'no solutions below binary exponent 100', flush=True)
    modes = [('odd', dict(seed_debits=3)), ('multiple of 16', dict(pay_three_order=5))]
    modes.extend((f'seed {q}', dict(seed_roots=(q,))) for q in (5, 17, 257))
    for name, options in modes:
        check(c, limits=FAR_LIMITS, sharp=True, **options)
        print(c, 'excluded', name, flush=True)


if __name__ == '__main__':
    if not sys.argv[1:]:
        verify_old_range()
        for core in (2187, 264627, 7960923):
            verify_core(core)
    elif sys.argv[1:] == ['baseline']:
        verify_old_range()
    else:
        for argument in sys.argv[1:]:
            verify_core(int(argument))
