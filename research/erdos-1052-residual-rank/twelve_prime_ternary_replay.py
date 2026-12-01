"""Close all repeated-three cases at twelve odd primes using compulsory components."""

from argparse import ArgumentParser
from pathlib import Path
from distinct_odd_components import PrimePowers, census, read_seeds


def run(table,count,fixed):
    missing={2}
    for x in fixed.values():
        missing.update(table.factors(x+1))
    return census(table,count,initial=(fixed,missing-fixed.keys(),2))


def main(gp):
    table=PrimePowers(1000000,read_seeds(Path('component-seed-witnesses.json'),gp))
    for count,fixed,n in [(2,{3:9,5:5},90),(4,{3:3,5:5,7:7,13:13},87360)]:
        hits,stats=run(table,count,fixed)
        assert hits=={n} and not stats['unresolved']
    cases=[{3:3**e,5:5,7:7,r:r} for e in (3,4) for r in (11,13)]
    cases.append({5:5,7:7,11:11,13:13})
    total=0
    for fixed in cases:
        hits,stats=run(table,12,fixed)
        assert not hits and not stats['unresolved']
        total+=stats['states']
        print('Exhausted',fixed,stats['states'],flush=True)
    print('Repeated-three exclusion complete',total,'states',flush=True)


if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('--gp',default='gp')
    args=parser.parse_args()
    if not __debug__:
        raise ValueError('Use enabled assertions.')
    main(args.gp)
