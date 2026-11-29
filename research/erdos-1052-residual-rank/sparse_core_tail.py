"""Exact perturbation check for arbitrary additional repeated odd primes."""
from fractions import Fraction as F
from core_frontier import divisors, run

CORES=(9,27,49,81,125,169,225,289,343,361,441,529)


if __name__=='__main__':
    for c in CORES:
        sigma=sum(F(1,d) for d in divisors(c))
        correction=1/(1-(1+2*sigma)/500)
        assert not run(c,[23,63,127,251,497],extra_factor=correction)
        print('additional repeated-prime reciprocal sum exceeds 1/500 at a>=40 for',c)
