"""Reprocess exponent-16 frontier rows by unpaid odd valuations and compulsory powers."""
from argparse import ArgumentParser
from collections import Counter
from math import prod
from pathlib import Path
import json

from distinct_odd_components import PrimePowers, census, v2
from residual_prime_debt import DebtSieve


def run(frontier, output, executable, begin, end, revisit, cutoff):
    source = frontier.read_text()
    rows = [json.loads(line) for line in source.splitlines()] if revisit else json.loads(source)
    end = len(rows) if end is None else min(end, len(rows))
    assert 0 <= begin <= end
    debt = DebtSieve(executable.resolve(),125000000)
    table = PrimePowers(cutoff,{16:{65537}},debt=debt,exterior_limit=125000000)
    counts = Counter()
    found = set()
    try:
        with output.open("w") as saved:
            for index in range(begin,end):
                if revisit:
                    fs, required, lower, upper, slots = rows[index]
                    fixed = {int(p):x for p,x in fs.items()}
                    missing = set(required)
                    sizes = [len(fixed)-1+slots]
                else:
                    odd, lower = rows[index]
                    fixed = {p:p**e for p,e in odd}
                    fixed[2] = 1 << 16
                    missing = set().union(*(table.factors(x+1) for x in fixed.values())) - fixed.keys()
                    slots = 17-v2(prod(x+1 for x in fixed.values()))
                    sizes = range(len(odd)+len(missing),len(odd)+slots+1)
                for size in sizes:
                    hits, stats = census(table,size,saved,(fixed,missing,lower),pivot_only=not revisit)
                    counts.update(stats)
                    found.update(hits)
                if (index+1)%100 == 0 or index == begin:
                    print(index+1,end,dict(counts),"solutions",sorted(found),flush=True)
    finally:
        debt.close()
    print("Completed rows",begin,end,dict(counts),"solutions",sorted(found),flush=True)
    return counts,found


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("frontier",type=Path)
    parser.add_argument("output",type=Path)
    parser.add_argument("--debt-checker",type=Path,required=True)
    parser.add_argument("--cutoff",type=int,default=100000)
    parser.add_argument("--begin",type=int,default=0)
    parser.add_argument("--end",type=int)
    parser.add_argument("--revisit",action="store_true",help="Input is the JSON-lines frontier from the first pass.")
    args = parser.parse_args()
    if not __debug__ or args.frontier.resolve() == args.output.resolve():
        raise ValueError("Enable assertions and select a separate output.")
    run(args.frontier,args.output,args.debt_checker,args.begin,args.end,args.revisit,args.cutoff)
