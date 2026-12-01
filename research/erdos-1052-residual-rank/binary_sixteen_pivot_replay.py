"""Verify the remaining binary-weight budget for an out-of-order compulsory power."""
from itertools import combinations
from math import gcd, prod
from pathlib import Path
from tempfile import TemporaryDirectory
from argparse import ArgumentParser

from binary_sixteen_debts import run
from compulsory_power_exterior import forced_exponents
from distinct_odd_components import valuation, v2
from outside_prime_growth import KNOWN


def positive_controls():
    checks = removed = 0
    for a,exponents in KNOWN:
        values = {2:1<<a,**{p:p**e for p,e in exponents.items()}}
        for p in exponents:
            other = sorted(set(exponents)-{p})
            for count in range(min(2,len(other))+1):
                for hidden in combinations(other,count):
                    fixed = {b:x for b,x in values.items() if b!=p and b not in hidden}
                    demands = prod(x+1 for x in fixed.values())
                    unpaid = demands//gcd(demands,2*prod(fixed.values()))
                    need = {p:p**max(1,valuation(unpaid,p))}
                    while unpaid%p==0:
                        unpaid//=p
                    saturated = prod(b for b,x in fixed.items()
                                     if demands%(x*(2 if b==2 else 1))==0)
                    slots = count+1
                    cap = a+2-v2(demands)-slots
                    bits = max(x.bit_length() for x in values.values())
                    arguments = fixed,{p},need,saturated,count,bits
                    _,broad = forced_exponents(*arguments,max_weak=bits,unpaid=unpaid)
                    _,tested = forced_exponents(*arguments,max_weak=bits,unpaid=unpaid,max_twos=cap)
                    expected = [(x,extra) for x,extra in broad if v2(x+1)<=cap]
                    assert expected==tested and any(x==values[p] for x,_ in tested)
                    removed += len(broad)-len(tested)
                    checks += 1
    assert removed>0
    print('Known-solution mandatory powers',checks,'excess-weight options removed',removed,flush=True)


def main(checker):
    positive_controls()
    with TemporaryDirectory(prefix='erdos1052-pivot-') as work:
        pending=Path(work)/'pending.jsonl'
        stats,hits=run(Path('binary16-nine-direct-rows.jsonl'),pending,checker,0,None,True,8000)
        assert not hits and not stats['unresolved'] and not pending.read_text()
        print('All nine exterior cases exhausted.',flush=True)


if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('--debt-checker',required=True,type=Path)
    args=parser.parse_args()
    if not __debug__:
        raise ValueError('Enable assertions.')
    main(args.debt_checker.resolve())
