"""Replay the three open binary-missing exterior cases from the twelve-base search."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, product
from math import gcd, isqrt, prod
from pathlib import Path

from distinct_odd_components import PrimePowers, census, checked_lift_range, read_seeds, v2, valuation
from semismooth_successors import bounded_successors, successor_choices


def trial(n):
    factors = {}
    for p in range(2, isqrt(n)+1):
        if n % p == 0:
            count = 0
            while n % p == 0:
                n //= p
                count += 1
            factors[p] = count
    if n > 1:
        factors[n] = 1
    return factors


def controls():
    # Hide pairs of bases in the fifth known solution with other bases either
    # already placed or still compulsory. Compare all candidate powers in a
    # small interval against direct factorization and independent weight tests.
    components = {2:2**18, 3:3, 5:625, 7:7, 11:11, 13:13, 19:19,
                  37:37, 79:79, 109:109, 157:157, 313:313}
    pairs = 0
    counted = 0
    for pair in combinations(list(components)[1:], 2):
        future = set(pair)
        rest = [p for p in components if p != 2 and p not in future]
        need = {p:p for p in rest[::3]}
        fixed = {p:x for p,x in components.items() if p not in future and p not in need}
        demands = prod(x+1 for x in fixed.values())
        caps = {p:valuation(x,p)+int(p==2)-valuation(demands,p) for p,x in fixed.items()}
        saturated = prod(p for p in caps if caps[p] == 0)
        target = 19-v2(demands)
        weights = [{1,v2(p+1)} if gcd(p+1,saturated)==1 else {1} for p in need]
        options = {target-sum(row) for row in product(*weights)}
        expected = {}
        bounded = {}
        for x in range(3, 1001, 2):
            fs = trial(x)
            if len(fs) != 1:
                continue
            base = next(iter(fs))
            if base in fixed or gcd(x+1,saturated) != 1:
                continue
            sf = trial(x+1)
            unknown = set(sf) - fixed.keys() - need.keys()
            if len(unknown) <= 2-int(base not in need):
                bounded[x]=(base,unknown)
            if (base in need or len(unknown) != 1
                    or any(e > caps[p] for p,e in sf.items() if p != 2 and p in fixed)):
                continue
            r = next(iter(unknown))
            unassigned = demands//gcd(demands, 2*prod(fixed.values()))
            unpaid = trial(unassigned)
            if any(q not in need and q != r and x % (q**e) for q,e in unpaid.items()):
                continue
            rw = {1,v2(r+1)} if gcd(r+1,saturated)==1 else {1}
            if any(sf[2]+w in options for w in rw):
                expected[x]=(base,r)
        result = successor_choices(fixed,demands,need,3,1000,saturated)
        assert result == expected, (pair, result.keys() ^ expected.keys())
        streamed = {x:(p,extra) for x,p,extra in bounded_successors(fixed,set(need),3,1000,saturated,2)}
        assert bounded == streamed
        for p,r in [pair,pair[::-1]]:
            if set(trial(components[p]+1))-fixed.keys()-need.keys()=={r}:
                assert components[p] in result
                pairs += 1
        counted += len(result)
    assert pairs > 0 and counted > 0
    print("Compared all 55 hidden pairs; positive known edges",pairs,"candidate powers",counted,flush=True)


def run(gp, checker):
    controls()
    lifts = checked_lift_range(checker.resolve(),125000000)
    table = PrimePowers(5000000,read_seeds(Path("component-seed-witnesses.json"),gp),lifts)
    total = Counter()
    for p in (947647,974179,1114111):
        fixed = {q:q for q in (3,5,7,13,67,1453,p)}
        hits, stats = census(table,12,initial=(fixed,{2,17,727},5000001))
        assert not hits
        total.update(stats)
        print(p,dict(stats),flush=True)
    print("Three binary-missing exterior cases exhausted:",dict(total),flush=True)
    for p in (6619867,6681679,8055007,8398339):
        fixed = {q:q for q in (3,5,7,13,67,1453,p)}
        fixed[2] = 1 << 20
        hits, stats = census(table,12,initial=(fixed,{17,727,61681},p+1))
        assert not hits and stats["required exterior power"] > 0
        print("Fixed binary exponent 20",p,dict(stats),flush=True)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--gp",default="gp")
    parser.add_argument("--lift-checker",type=Path,required=True)
    args = parser.parse_args()
    if not __debug__:
        raise ValueError("Enable assertions.")
    run(args.gp,args.lift_checker)
