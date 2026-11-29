"""Exact perturbation check for arbitrary additional repeated odd primes."""
from fractions import Fraction as F
from core_frontier import divisors, run

CORES=(9,27,49,81,125,169,225,289,343,361,441,529)


def short_replay():
    for c in CORES:
        sigma=sum(F(1,d) for d in divisors(c))
        correction=1/(1-(1+2*sigma)/500)
        assert not run(c,[23,63,127,251,497],extra_factor=correction)
        print('additional repeated-prime reciprocal sum exceeds 1/500 at a>=40 for',c)

def deep_replay():
    h = F(1, 10**21)
    limits = [23, 63, 127, 511] + [2000 * 4**i for i in range(27)]
    assert limits[-1] + 2 < 1 / h
    for c in (25, 121, 243, 625):
        sigma = sum(F(1, d) for d in divisors(c))
        correction = 1 / (1 - (1 + 2 * sigma) * h)
        assert not run(c, limits, amin=120, focused=True, extra_factor=correction)
        print('additional repeated-prime reciprocal sum exceeds 10^-21 at a>=120 for', c, flush=True)


if __name__ == '__main__':
    import sys
    if sys.argv[1:] == ['--deep']:
        deep_replay()
    else:
        assert not sys.argv[1:]
        short_replay()
