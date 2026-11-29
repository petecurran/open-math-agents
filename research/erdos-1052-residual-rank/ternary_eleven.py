"""Four reserved copies of three at the 3^11 core, with explicit binary margin."""
from fractions import Fraction as F

from core_cases import fixed_seed
from core_frontier import run
from extended_cores import FAR_LIMITS
from rank_classify import seeds


def verify():
    core = 3**11
    assert (1 + F(1, 2**55))**4 < 1 + F(1, 2**52)
    tables = seeds() | seeds(True)
    assert not any(fixed_seed(a, tables[a], core) for a in range(1, 55))
    limits = [k for k in FAR_LIMITS if k <= 137438953472000]
    assert limits[-1] == 137438953472000
    assert not run(core, limits, amin=52, focused=True, sharp=True, seed_debits=3**4)
    print('Four-copy exclusion verified at precision 52.')


if __name__ == '__main__':
    verify()
