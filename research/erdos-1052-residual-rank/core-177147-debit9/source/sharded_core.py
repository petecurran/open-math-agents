"""Resume a fixed-core proof by splitting one exact finite frontier."""
import argparse
import json
from pathlib import Path
import resource
import subprocess
import sys

from core_frontier import run


LIMITS = [23, 63, 127, 511] + [2000*4**j for j in range(34)]
MODES = {
    '5': {'seed_roots': (5,)}, '17': {'seed_roots': (17,)},
    '257': {'seed_roots': (257,)}, 'odd': {'seed_debits': 3},
    'high': {'pay_three_order': 5},
    'debit9': {'seed_debits': 9},
}


def save(path, value):
    tmp = path.with_suffix('.tmp')
    tmp.write_text(json.dumps(value, separators=(',', ':')) + '\n')
    tmp.replace(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('core', type=int)
    parser.add_argument('mode', choices=MODES)
    parser.add_argument('--cut', type=int, default=511, choices=LIMITS)
    parser.add_argument('--batch', type=int, default=12)
    parser.add_argument('--worker', type=int)
    args = parser.parse_args()
    assert args.batch > 0
    args.directory.mkdir(exist_ok=True, parents=True)
    manifest = args.directory / 'frontier.json'
    settings = [args.core, args.mode, args.cut, args.batch, LIMITS]
    opts = dict(amin=100, focused=True, sharp=True, allocate=True, **MODES[args.mode])
    if args.core in (42255027, 71648307):
        opts['required_simple'] = (31,)
    if not manifest.exists():
        assert args.worker is None
        roots = run(args.core, [k for k in LIMITS if k <= args.cut], **opts)
        assert len(roots) == len(set(roots))
        save(manifest, [settings, roots])
    stored, roots = json.loads(manifest.read_text())
    assert stored == settings
    batches = (len(roots) + args.batch-1)//args.batch
    if args.worker is not None:
        assert 0 <= args.worker < batches
        start = args.worker*args.batch
        prior = [tuple(x) for x in roots[start:start+args.batch]]
        resource.setrlimit(resource.RLIMIT_AS, (850*2**20, 850*2**20))
        remaining = run(args.core, [k for k in LIMITS if k > args.cut],
                        initial_frontier=(args.cut, prior), **opts)
        save(args.directory / f'shard-{args.worker}.json', remaining)
        return
    survivors = 0
    print('Prefix configurations', len(roots), 'batches', batches, flush=True)
    for i in range(batches):
        answer = args.directory / f'shard-{i}.json'
        if not answer.exists():
            cmd = [sys.executable, '-u', __file__, *sys.argv[1:], '--worker', str(i)]
            with (args.directory / f'shard-{i}.log').open('w') as log:
                subprocess.run(cmd, stdout=log, stderr=subprocess.STDOUT, check=True)
        survivors += len(json.loads(answer.read_text()))
        if i < 3 or (i+1)%25 == 0:
            print('Finished',i+1,'of',batches,'survivors',survivors,flush=True)
    print('All batches finished, surviving configurations', survivors, flush=True)


if __name__ == '__main__':
    main()
