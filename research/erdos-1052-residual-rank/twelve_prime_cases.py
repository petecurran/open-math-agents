"""Exhaust the 57 remaining exponent patterns from the twelve-prime abundance bound."""
from argparse import ArgumentParser
from pathlib import Path

from distinct_odd_components import PrimePowers, census, checked_lift_range, read_seeds
from residual_prime_debt import DebtSieve
from twelve_prime_abundance import TRACKED, classify


def run(table, cases, indices, count=12):
    for k, expected in [(1, {6}), (2, {60, 90}), (3, set()), (4, {87360}),
                        (5, set()), (6, set()), (7, set())]:
        hits, stats = census(table, k, domains={})
        assert hits == expected and not stats['unresolved']
    print('Positive controls and small counts passed', flush=True)
    for i in indices:
        row = cases[i]
        fixed = {p: p**lo for p, (lo, hi) in zip(TRACKED, row) if lo and lo == hi}
        domains = {p: ((p**lo if lo else 0), p**hi if hi else None if lo else 0)
                   for p, (lo, hi) in zip(TRACKED, row)}
        needed = {2} | {p for p, (lo, _) in zip(TRACKED, row) if lo}
        for x in fixed.values():
            needed.update(table.factors(x+1))
        hits, stats = census(table, count, initial=(fixed, needed-fixed.keys(), 2), domains=domains)
        assert not hits and not stats['unresolved'], (i, hits, stats)
        print('Empty case', i, row, stats['states'], flush=True)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--gp', default='gp')
    parser.add_argument('--count', type=int, choices=(12, 13), default=12)
    parser.add_argument('--debt-checker', type=Path, required=True)
    parser.add_argument('--lift-checker', type=Path, required=True)
    parser.add_argument('indices', nargs='*', type=int, help='Zero-based case indices, default all surviving cases.')
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit('Enable assertions.')
    if args.count == 12:
        cases = classify(1)
        assert len(cases) == 57
    else:
        from thirteen_prime_abundance import verify
        branches = verify()
        cases = [row for e in (1, 2, 3) for row in branches[e]]
    indices = args.indices or list(range(len(cases)))
    if not all(0 <= i < len(cases) for i in indices):
        raise ValueError(f'Expected case indices from 0 to {len(cases)-1}.')
    limit = 125000000
    seeds = read_seeds(Path('component-seed-witnesses.json'), args.gp)
    lifts = checked_lift_range(args.lift_checker.resolve(), limit)
    debt = DebtSieve(args.debt_checker.resolve(), limit)
    try:
        run(PrimePowers(1000000, seeds, lifts, debt), cases, indices, args.count)
    finally:
        debt.close()
    print('Completed', len(indices), 'case searches', flush=True)
