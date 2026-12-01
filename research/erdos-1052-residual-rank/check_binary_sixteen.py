"""Reconstruct the ordered frontier and require an empty final verification tree."""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory

from binary_sixteen_debts import run
from binary_sixteen_frontier import generate
from fixed_binary_ordered import full_factors
from binary_exponent_23 import PackedPowers
from fixed_binary_ordered import search

def check(executable, direct):
    assert (1 << 16)+1 == 65537
    assert full_factors(65537) == ((65537,1),)
    assert 65538*32768 == 65536*32769
    old,hits,_ = search(15,PackedPowers(350000),{},1)
    assert not hits and not old['open']
    coarser = Path('binary16-stage-9000.json')
    generate(coarser,9000,None)
    if direct:
        source,cutoff = coarser,8000
    else:
        source,cutoff = Path('binary16-stage-1500000.json'),100000
        generate(source,1500000,coarser)
    with TemporaryDirectory(prefix='erdos1052-binary16-') as output:
        output = Path(output)
        dest = output/'first.jsonl'
        stats,hits = run(source,dest,executable,0,None,False,cutoff)
        first = dest.read_text().splitlines()
        assert not hits and stats['unresolved']==len(first)
        if first:
            final = output/'final.jsonl'
            stats,hits = run(dest,final,executable,0,None,True,cutoff)
            unresolved = final.read_text().splitlines()
            assert not hits and stats['unresolved']==len(unresolved)
            if unresolved:
                raise ArithmeticError(f'{len(unresolved)} cases require further analysis')
    print('Verified zero solutions and zero unresolved cases at binary exponent 16.',flush=True)

if __name__ == '__main__':
    parser=ArgumentParser()
    parser.add_argument('--debt-checker',required=True,type=Path)
    parser.add_argument('--direct',action='store_true',help='Reprocess directly from the 9000-stage frontier.')
    args=parser.parse_args()
    if not __debug__:
        raise ValueError('Enable assertions.')
    check(args.debt_checker.resolve(),args.direct)
