"""Apply fine graph rows to surviving candidates from the immutable coarse scan."""
from argparse import ArgumentParser
import fcntl
from hashlib import sha256
import json
from pathlib import Path
import time

from missing_birth_scan import PROFILES, SIZE, write_atomic
from small_child_reduction import classify, log_interval, relaxed_base
from missing_three_graph import possible_prime


def small_exponents_close(d, prefix, paid, k):
    # Maximize the binary exponent below k subject to its known divisibility.
    multiple = 4 if prefix[1] == 5 else 2
    a = ((k-1)//multiple)*multiple
    j = 1 if d%3 == 1 else 2
    # All births have the same shift parity. Any excluded smaller shift
    # must already fail the necessary prime-power test or equal a fixed vertex.
    while j < 21 and (2**j*d-1 in prefix or not relaxed_base(2**j*d-1)):
        j += 2
    m = 0
    while (m+1)*(m+j) <= a+1-paid:
        m += 1
    return 2*((2**a+1)*d**m+1) < 2**207


def run(binary, coarse, output):
    source = Path(__file__).resolve().parent
    identity = {
        'coarse': sha256((coarse/'manifest.json').read_bytes()).hexdigest(),
        'binary': sha256(binary.read_bytes()).hexdigest(),
        'sources': {p.name: sha256(p.read_bytes()).hexdigest()
                    for p in sorted(source.glob('*.py'))},
    }
    previous = json.loads((coarse/'manifest.json').read_text())
    assert previous['binary'] == identity['binary']
    for name, digest in previous['algorithm'].items():
        assert sha256((source/name).read_bytes()).hexdigest() == digest
    index = output/'manifest.json'
    if index.exists():
        assert json.loads(index.read_text()) == identity
    else:
        write_atomic(index, identity)
    remaining = {(profile, paid, i) for profile, paid, count in PROFILES
                 for i in range((count+SIZE-1)//SIZE)}
    while remaining:
        completed = []
        for profile, paid, i in sorted(remaining, key=lambda item: (item[2], item[0])):
            base = coarse/f'{profile[-1]}-{i:04}.json'
            if not base.exists():
                continue
            original = base.read_bytes()
            digest = sha256(original).hexdigest()
            final = output/base.name
            if final.exists():
                assert json.loads(final.read_text())['input_hash'] == digest
            else:
                tested = json.loads(original)['remaining']
                pending = tested
                counts = []
                for height, k in ((65,50), (79,62), (96,77), (108,90)):
                    pending = [d for d in pending if
                               not small_exponents_close(d, profile, paid, k) or
                               not classify(binary, d, profile[1], height, k,
                                            second=profile[2],
                                            after_second=profile[3] if len(profile)>3 else None)]
                    counts.append(len(pending))
                write_atomic(final, {'input_hash': digest, 'tested': len(tested),
                                     'remaining_by_height': counts, 'remaining': pending})
                if tested:
                    print(f'prefix={profile[-1]} shard={i} tested={len(tested)} remaining={pending}',
                          flush=True)
                for fn in (log_interval, relaxed_base, possible_prime):
                    fn.cache_clear()
            completed.append((profile, paid, i))
        remaining.difference_update(completed)
        if not completed and remaining:
            time.sleep(20)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('coarse', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    assert __debug__
    args.output.mkdir(parents=True, exist_ok=True)
    with (args.output/'scan.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        run(args.binary.resolve(), args.coarse, args.output)
