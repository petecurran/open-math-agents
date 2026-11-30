"""Refine the five possible children of 607 using the terminal rows where applicable."""
from argparse import ArgumentParser
from fractions import Fraction
from math import isqrt
from pathlib import Path

import small_child_reduction as graph
from missing_birth_candidates import birth_limit, candidate_registers, prime_power_table
from missing_birth_deeper import small_exponents_close
from terminal_607 import PAID, PREFIX, SCHEDULE, verify as terminal_rows


def verify(binary):
    closed = terminal_rows(binary)
    assert 607*32-1==19423 and all(19423%t for t in range(2,isqrt(19423)+1))
    for j, ordinary_k in ((1,12),(5,31),(21,20),(25,20),(57,20)):
        w=607*2**j-1
        profile=PREFIX+(w,)
        settings=dict(second=19,after_second=607,suffix=(w,))
        assert graph.classify(binary,0,5,ordinary_k+15,ordinary_k,**settings)
        if j==5:
            continue
        _, ds = candidate_registers(profile, prime_power_table(birth_limit(ordinary_k)))
        assert ds<=closed.keys()
        pending=[]
        virtual_cost=Fraction(1,2**207)+Fraction(1,w+1)
        for d in sorted(ds):
            k=closed[d]
            # For a>=k the terminal graph already excludes this cut path.
            # For smaller a use the actual uncut retained product denominator.
            if (virtual_cost>Fraction(1,2**k)
                    or not small_exponents_close(d,profile,PAID+j,k)):
                pending.append(d)
        print(f'j={j}: {len(ds)} possible registers, {len(pending)} after the suffix bound.',flush=True)
        for h,k in SCHEDULE:
            pending=[d for d in pending if
                     not small_exponents_close(d,profile,PAID+j,k) or
                     not graph.classify(binary,d,5,h,k,**settings)]
            print(f'j={j}, height={h}, k={k}, remaining={len(pending)}',pending[:10],flush=True)
            if not pending:
                break
        assert not pending,(j,pending)
    print('Only 607*32-1 = 19423 survives the necessary conditions.',flush=True)


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('binary',type=Path)
    assert __debug__
    verify(parser.parse_args().binary.resolve())
