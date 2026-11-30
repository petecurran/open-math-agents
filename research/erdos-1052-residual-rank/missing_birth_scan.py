"""Checkpoint a two-height exhaustive scan of the small-birth register lists."""
from argparse import ArgumentParser
from functools import cache
import fcntl
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path

import small_child_reduction as graph
from missing_birth_candidates import birth_limit, candidate_registers, prime_power_table
from missing_three_graph import minimal_base, possible_prime


PROFILES = [((3, 11, 43), 6, 595458), ((3, 5, 79, 157), 8, 492155)]
HEIGHTS = ((41, 30), (52, 39))
SIZE = 256


def write_atomic(path, record):
    staging = path.with_suffix('.tmp')
    staging.write_text(json.dumps(record, sort_keys=True)+'\n')
    staging.replace(path)


def run(binary, output):
    flags = prime_power_table(birth_limit(24))
    profiles = []
    for prefix, paid, expected in PROFILES:
        _, choices = candidate_registers(prefix, flags)
        assert len(choices) == expected
        profiles.append((prefix, paid, sorted(choices)))
    del flags, choices
    root = Path(__file__).resolve().parent
    sources = sorted(root.glob('*.py')) + [root/'missing_three_graph.cpp']
    manifest = {
        'algorithm': {item.name: sha256(item.read_bytes()).hexdigest() for item in sources},
        'binary': sha256(binary.read_bytes()).hexdigest(),
        'chunk_size': SIZE,
        'heights': [list(row) for row in HEIGHTS],
        'lists': {str(prefix[-1]): sha256(' '.join(map(str, ds)).encode()).hexdigest()
                  for prefix, _, ds in profiles},
    }
    index = output/'manifest.json'
    if index.exists():
        assert json.loads(index.read_text()) == manifest, 'scan inputs differ'
    else:
        write_atomic(index, manifest)
    # This finite rational depends only on the fixed log scale.
    graph.ln2 = cache(graph.ln2)
    for shard in range(max((len(ds)+SIZE-1)//SIZE for _, _, ds in profiles)):
        for prefix, paid, ds in profiles:
            total = (len(ds)+SIZE-1)//SIZE
            if shard >= total:
                continue
            subset = ds[shard::total]
            path = output/f'{prefix[-1]}-{shard:04}.json'
            if path.exists():
                old = json.loads(path.read_text())
                assert old['tested'] == len(subset) and old['shard'] == shard
                continue
            remaining = subset
            counts = []
            for height, k in HEIGHTS:
                # All births share parity; fixed births already spent 'paid'.
                m = isqrt(k-paid)
                assert 2*((2**(k-1)+1)*max(subset)**m+1) < 2**207
                remaining = [d for d in remaining if not graph.classify(
                    binary, d, prefix[1], height, k, second=prefix[2],
                    after_second=prefix[3] if len(prefix)>3 else None)]
                counts.append(len(remaining))
            write_atomic(path, {'shard': shard, 'tested': len(subset),
                                'remaining_by_height': counts, 'remaining': remaining})
            print(f'prefix={prefix[-1]} shard={shard}/{total} tested={len(subset)} remaining={counts}',
                  flush=True)
            for fn in (graph.log_interval, graph.relaxed_base, possible_prime):
                fn.cache_clear()
            if hasattr(minimal_base, 'cache_clear'):
                minimal_base.cache_clear()


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    assert __debug__
    args.output.mkdir(parents=True, exist_ok=True)
    with (args.output/'scan.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        run(args.binary.resolve(), args.output)
