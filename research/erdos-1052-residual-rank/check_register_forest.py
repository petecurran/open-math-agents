"""Compare the two-register branch search with full subset enumeration."""
from argparse import ArgumentParser
from pathlib import Path
from random import Random
from subprocess import run


def verify(binary):
    rng = Random(1052)
    for trial in range(500):
        size = rng.randint(2, 11)
        rows = []
        for i in range(size):
            parent = rng.randrange(-1, i)
            lower = rng.randrange(1, 40)
            rows.append((parent, rng.randrange(size), lower, lower + rng.randrange(4),
                         rng.randrange(1, 8), rng.randrange(3) if parent == -1 else 0))
        budget = rng.randrange(1 + sum(r[4] for r in rows))
        caps = [rng.randrange(4), rng.randrange(4)]
        target = rng.randrange(1 + sum(r[3] for r in rows))
        upper = target + rng.randrange(7)
        allowed = False
        for mask in range(1 << size):
            chosen = [i for i in range(size) if mask & (1 << i)]
            parents = [rows[i][0] for i in chosen if rows[i][0] >= 0]
            if set(parents) - set(chosen) or len(set(parents)) != len(parents):
                continue
            if len({rows[i][1] for i in chosen}) != len(chosen):
                continue
            if sum(rows[i][4] for i in chosen) > budget:
                continue
            if any(sum(rows[i][5] == k for i in chosen) > cap for k, cap in enumerate(caps, 1)):
                continue
            if sum(rows[i][2] for i in chosen) <= upper and sum(rows[i][3] for i in chosen) >= target:
                allowed = True
                break
        lines = [f"{size} {budget} {caps[0]} {caps[1]}",
                 *(" ".join(map(str, r)) for r in rows), f"{target} {upper}"]
        result = run([binary, "--registers"], input="\n".join(lines), text=True, capture_output=True)
        assert result.returncode == int(allowed), (trial, lines, result.stdout, result.stderr)
    print("All 500 budgeted two-register forests agreed with subset enumeration.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    assert __debug__
    verify(parser.parse_args().binary.resolve())
