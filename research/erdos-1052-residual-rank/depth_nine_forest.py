"""Check restrictions on the prime divisors of (17^512+1)/2 in the 17-and-11 case."""
from collections import Counter
from math import gcd, isqrt
from pathlib import Path
import subprocess
import tempfile

from certified_factors import factor
from quant_replay import odd
from unique_repeat import forest

N = (17**512 + 1) // 2
LIMITS = [23, 63, 127, 511, 2000, 8000, 32000, 128000]
BOUND = 10**14


def check_small_forests():
    cutoff = LIMITS[-1]
    assert all(N % q for q in range(1025, cutoff + 1, 1024))
    profiles = forest(11, LIMITS, 17, 100, 512)
    assert len(profiles) == 18678
    products = set()
    for roots in profiles:
        divisors = [1]
        for r in roots:
            divisors += [d * r for d in divisors]
        products.update(d for d in divisors if d % 32 == 1)
    assert len(products) == 53752
    residues = {pow(17, j, 512): j for j in range(32)}
    assert len(residues) == 32
    for d in products:
        j0 = residues[pow(d, -1, 512)]
        assert gcd(pow(2 * d * 17**j0, 32, N) - 1, N) == 1, d
    print(f'Checked {len(products)} products in {len(profiles)} forests through {cutoff}.', flush=True)


def direct_pool(limit):
    # Independent scan of every prime, factoring shifts by trial division.
    sieve = bytearray([1]) * (limit + 1)
    for i in range(2, isqrt(limit) + 1):
        if sieve[i]:
            sieve[i*i::i] = bytes((limit - i*i) // i + 1)
    available = set()
    for x in range(7, limit + 1, 6):
        if not sieve[x] or x in (7, 13, 31):
            continue
        factors = Counter(factor(odd(x + 1)))
        factors.pop(17, None)
        if x in (43, 61, 67, 103) or all(v == 1 and q in available for q, v in factors.items()):
            available.add(x)
    return sorted(available)


def check_large_pool():
    source = Path(__file__).with_name('successor_pool.cpp')
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / 'pool'
        subprocess.run(['c++', '-std=c++17', '-O3', str(source), '-lgmpxx', '-lgmp', '-o', str(binary)],
                       check=True)
        control = 10**6
        lines = subprocess.check_output([str(binary), str(control), 'list'], text=True).splitlines()
        assert list(map(int, lines[1:])) == direct_pool(control)
        result = subprocess.check_output([str(binary), str(BOUND)], text=True).splitlines()
        assert result == [f'bound {BOUND}, pool 256398, odd parts checked 83522',
                          'exponent bits 11070077, gcd 1'], result
        print(*result, sep='\n', flush=True)


if __name__ == '__main__':
    assert pow(2, N-1, N) != 1
    assert N < BOUND**2 * 17**490
    check_small_forests()
    check_large_pool()
