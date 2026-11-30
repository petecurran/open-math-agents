"""Prove finite bounds on prime chains using residue graphs read in reverse."""

from argparse import ArgumentParser
import json
from math import isqrt, prod
from pathlib import Path

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def residue_map(word, p, multipliers):
    """Nonzero residues x that survive the whole word map to (x+offset)/scale."""
    scale, offset = 1, 0
    blocked = {0}
    for letter in word:
        offset = (offset + scale) % p
        scale = scale * multipliers[letter] % p
        blocked.add(-offset % p)
    inverse = pow(scale, -1, p)
    return [-1 if x in blocked else (x + offset) * inverse % p - 1 for x in range(1, p)]


def periodic_obstruction(word, primes, multipliers):
    """Return a modulus for which no residue survives indefinitely many copies."""
    for p in primes:
        table = residue_map(word, p, multipliers)
        remaining = set(range(p - 1))
        while remaining:
            following = {table[x] for x in remaining if table[x] >= 0}
            if following == remaining:
                break
            remaining = following
        if not remaining:
            return p
    raise ValueError(f'Unresolved periodic word of length {len(word)}')


def check_catalog(reverse_periods, multipliers):
    """Match every recurrent period to the exact forward word used in Lean."""
    rows = json.loads(Path(__file__).with_name('prime-chain-periods-forward.json').read_text())
    forward = set()
    for reverse_word in reverse_periods:
        word = reverse_word[::-1]
        canonical = min(word[i:] + word[:i] for i in range(len(word)))
        forward.add(''.join(str(h) for h in canonical))
    require(len(rows) == len(forward) and {w for w, _, _ in rows} == forward,
            'Recurrent periods disagree with the Lean catalog')
    for w, p, copies in rows:
        period = bytes(map(int, w))
        require(copies > 0, 'Each obstruction must have positive length')
        # Read the forward block backward to compare against the inverse modular map.
        table = residue_map(period[::-1] * copies, p, multipliers)
        require(all(x < 0 for x in table), ('incomplete obstruction', w, p, copies))
    print(f'All {len(rows)} forward periods and their specified finite obstructions agree.')


def lift(dest, labels, words, prime, multipliers):
    width = prime - 1
    tab = np.array([residue_map(w, prime, multipliers) for w in words], dtype=np.int32)
    edges = np.full((len(dest), width, 2), -1, dtype=np.int32)
    for h in range(2):
        table = tab[labels[:, h]]
        valid = (dest[:, h, None] >= 0) & (table >= 0)
        edges[:, :, h] = np.where(valid, dest[:, h, None] * width + table, -1)
    return edges.reshape((-1, 2))


def recurrent_edges(edges):
    """Keep exactly the edges whose endpoints lie in one strongly connected component."""
    rows, labels = np.where(edges >= 0)
    cols = edges[rows, labels]
    size = len(edges)
    matrix = csr_matrix((np.ones(len(rows), dtype=bool), (rows, cols)), shape=(size, size))
    ncomponents, component = connected_components(matrix, directed=True, connection='strong')
    crosses_components = component[rows] != component[cols]
    edges[rows[crosses_components], labels[crosses_components]] = -1
    return ncomponents, component


def compress(edges, component_count, component, old_labels, old_words, p, primes, multipliers,
             known_obstructions):
    degree = (edges >= 0).sum(axis=1)
    branch = np.flatnonzero(degree == 2)
    branched = np.zeros(component_count, dtype=bool)
    branched[component[branch]] = True
    rings = np.flatnonzero((degree == 1) & ~branched[component])
    _, distinct = np.unique(component[rings], return_index=True)
    ring_roots = rings[distinct]
    branch_index = np.full(len(edges), -1, dtype=np.int32)
    branch_index[branch] = np.arange(len(branch), dtype=np.int32)
    width = p - 1

    def follow(v, h):
        start = v
        parts = []
        while True:
            parts.append(old_words[old_labels[v // width, h]])
            v = edges[v, h]
            if v == start or branch_index[v] >= 0:
                return v, b''.join(parts)
            h = int(edges[v, 0] < 0)

    killers = set()
    for root in ring_roots:
        _, word = follow(root, int(edges[root, 0] < 0))
        # Repeating a rotated primitive period describes the same closed orbit.
        period = word[:(word + word).find(word, 1)]
        key = min(period[j:] + period[:j] for j in range(len(period)))
        if key not in known_obstructions:
            known_obstructions[key] = periodic_obstruction(key, primes, multipliers)
        killers.add(known_obstructions[key])
    dest = np.empty((len(branch), 2), dtype=np.int32)
    labels = np.empty_like(dest)
    ids = {}
    for i, v in enumerate(branch):
        for h in range(2):
            target, word = follow(v, h)
            dest[i, h] = branch_index[target]
            labels[i, h] = ids.setdefault(word, len(ids))
    require((dest >= 0).all(), 'A compressed edge did not terminate on a branching vertex')
    return dest, labels, list(ids), len(ring_roots), sorted(killers)


def verify(multipliers, stages, extra_primes):
    primes = tuple(dict.fromkeys(stages + extra_primes))
    for p in primes:
        require(p >= 3 and all(p % d for d in range(2, isqrt(p) + 1)), ('invalid prime', p))
    require(all(m >= 2 and all(m % p for p in primes) for m in multipliers), 'invalid multiplier')
    dest = np.array([[0, 0]], dtype=np.int32)
    labels = np.array([[0, 1]], dtype=np.int32)
    words = [bytes([0]), bytes([1])]
    known_obstructions = {}
    for p in stages:
        require(len(dest) * (p - 1) < 2**30, 'array index exceeds the implementation bound')
        edges = lift(dest, labels, words, p, multipliers)
        count, component = recurrent_edges(edges)
        dest, labels, words, nrings, killers = compress(
            edges, count, component, labels, words, p, primes, multipliers, known_obstructions)
        print(f'mod {p}: {len(dest)} branching vertices, {nrings} isolated cycles, '
              f'cycle obstructions {killers}', flush=True)
        if not len(dest):
            break
    require(not len(dest), 'An unresolved branching component remains')
    if multipliers == (128, 2048):
        check_catalog(known_obstructions, multipliers)
    modulus = prod(primes)
    print(f'Multipliers {multipliers}: no directed cycle modulo {modulus}.')
    print(f'Every finite prime chain has at most {modulus + max(primes)} edges.')


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('case', choices=['8-128', '32-512', '128-2048'])
    case = cli.parse_args().case
    if case == '128-2048':
        verify((128, 2048), (7, 11, 13, 17, 19, 23, 29, 31, 37), (61, 127))
    elif case == '32-512':
        verify((32, 512), (7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43), (47,))
    else:
        verify((8, 128), (7, 11, 13, 17, 19), (127, 8191))
