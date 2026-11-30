"""Exact complementary cases for a uniform bound beyond predecessor 3."""
from argparse import ArgumentParser
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import isqrt
from pathlib import Path
import subprocess

from missing_three_graph import W, graph, log_bounds, minimal_base, possible_base

log_interval = cache(log_bounds)


def predecessor(x):
    z = x + 1
    return z // (z & -z)


def reach_obstruction():
    primes = [p for p in range(5, 10001) if all(p % j for j in range(2, isqrt(p)+1))]
    for b in range(2,48):
        if b in (2,3,5):
            continue
        x = 3**b
        while True:
            x = predecessor(x)
            assert x not in (1,3), b
            if x % 3 == 0 or any(p < x and x % p == 0 and x % (p*p) for p in primes):
                break
    assert 3**47 < 2**75
    print('All 43 intermediate exponents reach an impossible component.', flush=True)


def ln2():
    exact = sum(F(2*W, (2*i+1)*3**(2*i+1)) for i in range(50))
    return exact, exact + F(2*W*9, 101*3**101*8)


def certify(binary, rows, lower, upper, budget=None):
    assert lower > 0
    lo = lower.numerator // lower.denominator
    hi = -(-upper.numerator // upper.denominator)
    header = str(len(rows)) if budget is None else f'{len(rows)} {budget}'
    lines = [header, *(' '.join(map(str, row)) for row in rows), f'{lo} {hi}']
    args = [str(binary)] if budget is None else [str(binary), '--budget']
    result = subprocess.run(args, input='\n'.join(lines), text=True, capture_output=True)
    if result.returncode or not result.stdout.startswith('excluded '):
        raise ValueError((result.stdout, result.stderr, header, lo, hi))


def small_budget(binary):
    rows = graph(76, include_cost=True)
    # R(a) is exact. The retained cost is at most a, so every component
    # rooted at 1 or 3 is strictly below 3*2^a < 2^76.
    assert 3 * 2**74 < 2**76 and 3**48 > 2**76
    lo, hi = ln2()
    loss = F(2*W, 2**30-2)
    for a in range(1,75):
        seed_lo, seed_hi = log_interval(2**a)
        certify(binary, rows, lo - seed_hi - loss, hi - seed_lo, a)
    print('All 74 binary exponents passed with H > 2^-30.',flush=True)


def fixed_component(binary, b, h, k):
    terminal = 3**b
    path = []
    x = terminal
    while x not in (1,3):
        path.append(x)
        x = predecessor(x)
    assert terminal < 2**k
    root = x
    forbidden = {minimal_base(y) for y in path}
    # These three known traces consist solely of prime powers.
    assert set(path) == {2:{9,5},3:{27,7},5:{243,61,31}}[b]
    parent, bases, birth = {}, {}, {}
    pending = [1,3]
    while pending:
        x = pending.pop()
        y = 2*x-1
        while y < 2**h:
            if y >= 5 and y % 3:
                p = possible_base(y)
                if p is not None and p not in forbidden:
                    parent[y], bases[y] = x,p
                    birth[y] = y if x in (1,3) else birth[x]
                    pending.append(y)
            y = 2*y+1
    order = sorted(parent)
    births = sum(parent[y] in (1,3) for y in order)
    candidates = [y for y in order if parent[y] == 3]
    cap = min(len(candidates), b-int(root == 3))
    lo, hi = ln2()
    tail = F(2*births+8, 2**h-1)
    lower = lo - (tail+F(2,2**k-2)+F(1,2**k))*W - sum(log_interval(y)[1] for y in path)
    upper = hi - sum(log_interval(y)[0] for y in path)
    count = 0
    for allowed in combinations(candidates, cap):
        omitted = set(candidates).difference(allowed)
        nodes = [y for y in order if birth[y] not in omitted]
        ids = {y:i for i,y in enumerate(nodes)}
        groups = {p:i for i,p in enumerate(sorted({bases[y] for y in nodes}))}
        rows = [(ids.get(parent[y],-1), groups[bases[y]], *log_interval(y)) for y in nodes]
        certify(binary, rows, lower, upper)
        count += 1
    # If a < k, the numerator argument bounds 1/(2H) by this denominator.
    assert 2*((2**(k-1)+1)*3**b+1) < 2**75
    print(f'B={b}, a>={k}, H>2^-{k}: {count} root subsets excluded.',flush=True)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('binary',type=Path)
    program = parser.parse_args().binary.resolve()
    assert __debug__
    reach_obstruction()
    small_budget(program)
    for row in ((2,18,10),(3,18,10),(5,65,50)):
        fixed_component(program, *row)
