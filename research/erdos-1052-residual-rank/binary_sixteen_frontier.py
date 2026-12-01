"""Reconstruct an ordered-search frontier for a=16 and compare its exact contents."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import json

from binary_exponent_23 import PackedPowers
from fixed_binary_ordered import search


def generate(destination,limit,prior):
    inputs = json.loads(prior.read_text()) if prior else [([],3)]
    table = PackedPowers(limit)
    pending = set()
    counts = Counter()
    def save(fixed, slots, least, upper):
        assert slots > 0 and least <= upper
        pending.add((tuple(sorted(fixed.items())),least))
    for index,(fixed,least) in enumerate(inputs):
        cc,hits,_ = search(16,table,dict(fixed),1,exponent_floors={65537:2},
                           initial_least=least,report_open=save)
        assert not hits
        counts.update(cc)
        if (index+1)%500 == 0:
            print(index+1,len(inputs),dict(counts),len(pending),flush=True)
    output = json.dumps(sorted(pending))
    if destination.exists():
        assert json.loads(output) == json.loads(destination.read_text())
    else:
        destination.write_text(output+"\n")
    print("Checked",limit,"input rows",len(inputs),"pending",len(pending),"counts",dict(counts),flush=True)


if __name__ == "__main__":
    parser=ArgumentParser()
    parser.add_argument("destination",type=Path)
    parser.add_argument("limit",type=int)
    parser.add_argument("--prior",type=Path)
    args=parser.parse_args()
    if not __debug__:
        raise ValueError("Enable assertions.")
    generate(args.destination,args.limit,args.prior)
