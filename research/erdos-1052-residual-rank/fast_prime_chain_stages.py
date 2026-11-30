"""Generate the forward Lean graph tables using compact arrays for the large layers."""

from argparse import ArgumentParser
from array import array
from pathlib import Path

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components

import generate_prime_chain_stages as generator

PRIMES = [7, 11, 13, 17, 19, 23, 29, 31, 37]


def product(parent, p):
    transitions = {}
    edges = np.full((len(parent), p, 2), -1, dtype=np.int32)
    for v, row in enumerate(parent):
        for h, edge in enumerate(row):
            if edge is None:
                continue
            dest, word = edge
            if word not in transitions:
                target = np.arange(p, dtype=np.int32)
                survives = target != 0
                for bit in word:
                    target = ((2048 if bit else 128) * target - 1) % p
                    survives &= target != 0
                transitions[word] = np.where(survives, target, -1)
            residue = transitions[word]
            edges[v, :, h] = np.where(residue >= 0, dest*p + residue, -1)
    return edges.reshape((-1, 2))


def natural_array(values):
    result = array('I')
    result.frombytes(values.astype(np.uint32, copy=False).tobytes())
    assert result.itemsize == 4
    return result


def certificate(parent, p, edges):
    size = len(edges)
    origin, choice = np.nonzero(edges >= 0)
    dest = edges[origin, choice]
    adjacency = csr_matrix((np.ones(len(dest), dtype=bool), (origin, dest)), shape=(size, size))
    count, group = connected_components(adjacency, directed=True, connection='strong')
    del adjacency
    outside = group[origin] != group[dest]
    src, dst = group[origin[outside]], group[dest[outside]]
    # Independently check the topological orientation used for longest-path rank.
    if np.any(dst >= src):
        raise ValueError('SCC labels are not in reverse topological order')
    rank = np.zeros(count, dtype=np.int32)
    order = np.argsort(src, kind='stable')
    for c, d in zip(src[order], dst[order]):
        rank[c] = max(rank[c], 1 + rank[d])
    ranks = natural_array(rank[group])
    edges[origin[outside], choice[outside]] = -1
    del rank, src, dst, order, origin, dest, choice, outside

    degree = (edges >= 0).sum(axis=1, dtype=np.uint8)
    branches = np.flatnonzero(degree == 2)
    branched = np.zeros(count, dtype=bool)
    branched[group[branches]] = True
    cyclic = np.flatnonzero((degree == 1) & ~branched[group])
    _, first = np.unique(group[cyclic], return_index=True)
    dense = np.sort(np.concatenate((branches, cyclic[first])))
    index = np.full(size, -1, dtype=np.int32)
    index[dense] = np.arange(len(dense))
    # Pointer doubling computes distance to the next anchor on every forced path.
    active = (degree == 1) & (index < 0)
    jump = np.where(active, edges.max(axis=1), np.arange(size, dtype=np.int32))
    distance = active.astype(np.int32)
    for _ in range(size.bit_length()):
        if not np.any(active[jump]):
            break
        distance += distance[jump]
        jump = jump[jump]
    if np.any(active[jump]):
        raise ValueError('An unanchored cycle survived')
    distances = natural_array(distance)
    del degree, group, jump, distance, active, branched, cyclic
    shorts = {}
    contracted = []
    for vertex in dense.tolist():
        row = []
        for h in range(2):
            v = vertex
            bit = h
            suffix = bytearray()
            word = bytearray()
            if edges[v, bit] < 0:
                row.append(None)
                continue
            while True:
                word.extend(parent[v//p][bit][1])
                v = int(edges[v, bit])
                if index[v] >= 0:
                    break
                bit = int(edges[v, 0] < 0)
                suffix.append(bit)
            shorts[vertex, h] = v, bytes(suffix)
            row.append((int(index[v]), bytes(word)))
        contracted.append(row)
    return contracted, ranks, distances, dense.tolist(), shorts, len(branches)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('out', type=Path)
    parser.add_argument('last_prime', choices=PRIMES, type=int)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    generator.project = args.out
    parent = [[(0, bytes([0])), (0, bytes([1]))]]
    prev = None
    for p in PRIMES:
        edges = product(parent, p)
        data = certificate(parent, p, edges)
        generator.render(p, prev, edges, data)
        parent = data[0]
        print('Branches', data[-1], 'rings', len(parent)-data[-1],
              'maximum word', max(len(e[1]) for row in parent for e in row if e), flush=True)
        del edges, data
        if p == args.last_prime:
            break
        prev = p
    if p == PRIMES[-1]:
        import json
        with (args.out/'final-rings.json').open('w') as output:
            json.dump([[None if e is None else [e[0], e[1].hex()] for e in row] for row in parent], output)
