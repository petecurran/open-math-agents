"""Regenerate the prefix and check the coverage and terminal record of every batch."""
from collections import Counter
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "source"))
from core_frontier import run


def check(directory):
    prefix = [23, 63, 127, 511]
    refinements = [2000 * 4**j for j in range(34)]
    with redirect_stdout(StringIO()):
        expected = run(177147, prefix, amin=100, focused=True, sharp=True,
                       allocate=True, seed_debits=9)
    manifest = directory / "frontier.json"
    settings, roots = json.loads(manifest.read_text())
    assert settings == [177147, "debit9", 511, 4, prefix + refinements]
    assert len(expected) == len(set(expected)) == 476
    assert expected == [tuple(root) for root in roots]
    batches = range(119)
    assert {p.name for p in directory.glob("shard-*.json")} == {
        f"shard-{i}.json" for i in batches}
    histogram = Counter()
    terminal_cutoffs = []
    for i in batches:
        assert json.loads((directory / f"shard-{i}.json").read_text()) == []
        rows = (directory / f"shard-{i}.log").read_text().splitlines()
        assert 1 <= len(rows) <= len(refinements)
        for j, line in enumerate(rows):
            core, cutoff, number, examples = line.split(" ", 3)
            assert int(core) == 177147 and int(cutoff) == refinements[j]
            if j + 1 == len(rows):
                assert number == "0" and examples == "[]"
            else:
                assert int(number) > 0
        last = refinements[len(rows) - 1]
        histogram[last] += 1
        terminal_cutoffs.append(last)
    maximum = max(terminal_cutoffs)
    assert maximum < 2**103
    return {
        "core": 177147, "reserved_factor": 9,
        "prefix_sha256": sha256(manifest.read_bytes()).hexdigest(),
        "configurations": len(expected), "batches": len(batches), "survivors": 0,
        "largest_cutoff_used": maximum, "batches_by_terminal_cutoff": dict(sorted(histogram.items())),
        "terminal_cutoff_in_batch_order": terminal_cutoffs,
        "source_sha256": {p.name: sha256(p.read_bytes()).hexdigest()
                          for p in sorted((HERE / "source").glob("*.py"))},
    }


if __name__ == "__main__":
    print(json.dumps(check(Path(sys.argv[1])), indent=2))
