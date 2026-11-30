"""End-to-end checks for the missing-value census and small terminal primes."""
from argparse import ArgumentParser
from pathlib import Path

from mersenne_terminal_choices import remaining, route
from missing_factor_paths import choices
from small_two_registers import forest, excludes, W
from fractions import Fraction


SURVIVORS = {9, 27, 31, 243, 381, 1143, 2187, 3429}


def gate(binary, p, present, h, k):
    fixed = route(p,1,3*p)
    if present and fixed is None:
        return
    paths, absent = ((fixed,), ()) if present else ((), (p,))
    rows,lo,hi = forest(p*3**h,paths,h,absent=absent)
    budget = sum(row[4] for row in rows)
    assert budget < 2**30 and sum(row[3] for row in rows) + max(0,hi) < 2**126
    loss = Fraction(1,2**200) + Fraction(2,2**k-2)
    assert excludes(binary,rows,lo-W*loss,hi,budget,len(rows),len(rows)), (p,present,h,k)


def replay(binary):
    possible = []
    survivors = set()
    for d in range(5, 8192, 2):
        if not list(choices(d, 13)):
            continue
        possible.append(d)
        ms = remaining(binary, d, 13)
        if ms:
            assert ms == ['tail'], (d, ms)
            survivors.add(d)
    assert len(possible) == 643 and survivors == SURVIVORS, (len(possible),survivors)
    print('All 4094 odd missing values checked. 643 survived factor paths; final list',
          sorted(survivors), flush=True)
    for p in (5,7):
        gate(binary,p,False,18,4)
        gate(binary,p,True,18,6)
    for p,k in ((11,6),(13,6),(19,7),(23,13),(31,10)):
        gate(binary,p,False,18,k)
    print('Checked the global exclusions of 5 and 7 and five conditional terminal factors.',
          flush=True)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    replay(args.binary.resolve())
