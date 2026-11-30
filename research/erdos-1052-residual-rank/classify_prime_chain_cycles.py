"""Classify the cycles surviving all nine primes in the 128/2048 sieve."""
from collections import Counter
from math import gcd, lcm, prod
from pathlib import Path
import json

PRIMES = (7, 11, 13, 17, 19, 23, 29, 31, 37)
MODULUS = prod(PRIMES)


def apply_word(x, word, modulus):
    for bit in word:
        multiplier = 2048 if bit == '1' else 128
        x = (multiplier * x - 1) % modulus
        if gcd(x, modulus) != 1:
            return None
    return x


def cycle_lengths(word, p):
    successors = {v: apply_word(v, word, p) for v in range(1, p)}
    remaining = set(successors)
    while True:
        image = {successors[v] for v in remaining} - {None}
        if image == remaining:
            break
        remaining = image
    lengths = {}
    for v in remaining:
        x = successors[v]
        length = 1
        while x != v:
            x = successors[x]
            length += 1
        lengths[v] = length
    return lengths


def classify():
    catalog = json.loads(Path(__file__).with_name('prime-chain-periods-forward.json').read_text())
    survivors = {}
    for word, _, _ in catalog:
        local = [cycle_lengths(word, p) for p in PRIMES]
        if all(local):
            survivors[word] = local
    exceptional = '00111001111110111'
    assert set(survivors) == {'0', exceptional}

    # The period of a tuple in a direct product is the lcm of its periods.
    points = Counter({1: 1})
    for lengths in survivors['0']:
        counts = Counter()
        for old_length, count in points.items():
            for local_length in lengths.values():
                counts[lcm(old_length, local_length)] += count
        points = counts
    assert all(count % length == 0 for length, count in points.items())
    constant_cycles = sum(count // length for length, count in points.items())
    assert sum(points.values()) == 280800 and constant_cycles == 768

    local = survivors[exceptional]
    assert all(len(lengths) == 1 and list(lengths.values()) == [1] for lengths in local)
    residues = [next(iter(lengths)) for lengths in local]
    seed = sum(v*(MODULUS//p)*pow(MODULUS//p, -1, p) for p, v in zip(PRIMES, residues)) % MODULUS
    assert seed == 172660056857
    x = seed
    orbit = []
    for bit in exceptional:
        orbit.append(x)
        x = apply_word(x, bit, MODULUS)
    assert x == seed and len(set(orbit)) == len(exceptional) == 17
    assert all(any(x % p not in available for p, available in zip(PRIMES, survivors['0']))
               for x in orbit)
    print('Catalog survivors:', '0 and', exceptional)
    print('Constant-128 cycles:', constant_cycles, 'on', sum(points.values()), 'residues')
    print('Exceptional cycle:', len(orbit), 'distinct residues, canonical starting residue', seed)
    print('Total:', constant_cycles+1, 'cycles on', sum(points.values())+len(orbit), 'residues')


if __name__ == '__main__':
    classify()
