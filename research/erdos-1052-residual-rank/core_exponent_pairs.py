"""Compare binary exponents without choosing a repeated odd core."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import gcd, prod
import argparse

from fixed_binary_ordered import PrimePowers, full_factors, search


def abundance(p):
    return Fraction(p + 1, p)


@cache
def integer_tree(value):
    weight = 0
    counts = Counter()
    for prime, exponent in full_factors(value):
        if prime == 2:
            weight += exponent
            continue
        counts[prime] += exponent
        child_weight, descendants = integer_tree(prime + 1)
        weight += exponent * child_weight
        for q, multiplicity in descendants.items():
            counts[q] += exponent * multiplicity
    return weight, counts


def signature(a):
    weight, counts = integer_tree(2**a + 1)
    assert 2**weight == (2**a + 1) * prod(abundance(p)**m for p, m in counts.items())
    return weight - a, counts


def compatible(first, second):
    weight_a, path_a = first
    weight_b, path_b = second
    if weight_a != weight_b:
        return None
    changes = {p: path_b[p] - path_a[p] for p in path_a.keys() | path_b.keys()}
    if any(abs(m) > 1 for m in changes.values()):
        return None
    return sorted(p for p,m in changes.items() if m == -1), sorted(p for p,m in changes.items() if m == 1)


def fits_support(a, present, absent):
    supplied = (2**a + 1) * prod(p+1 for p in present)
    return all(supplied % p for p in absent) and all(supplied % (p*p) for p in present)


def clique_number(neighbors):
    """Exact maximum clique, with a witness. Each call only adds larger vertices."""
    best = []

    def expand(selected, options):
        nonlocal best
        if len(selected) > len(best):
            best = selected
        while len(selected) + len(options) > len(best):
            vertex = options.pop()
            expand(selected + [vertex], [v for v in options if v in neighbors[vertex]])

    expand([], sorted(neighbors, reverse=True))
    return best


def run(limit, check_mixed=False):
    values = {a: signature(a) for a in range(1, limit+1)}
    neighbors = {a: set() for a in values}
    pairs = admissible = nested = 0
    adjacent = []
    near_nested = []
    for a,b in combinations(values, 2):
        change = compatible(values[a], values[b])
        if change is None:
            continue
        removed, added = change
        pairs += 1
        ratio = abundance(2**a) / abundance(2**b)
        assert ratio == prod(abundance(p) for p in added) / prod((abundance(p) for p in removed), start=Fraction(1))
        if not fits_support(a,removed,added) or not fits_support(b,added,removed):
            continue
        neighbors[a].add(b)
        neighbors[b].add(a)
        admissible += 1
        if removed:
            continue
        nested += 1
        assert min(added) > 2**a
        if len(added) == 1:
            assert b-a in (1,2)
            adjacent.append((a,b))
        if b <= 2*a:
            root = (2**b+1) // gcd(2**a+1, 2**b+1)
            assert full_factors(root) == ((root,1),)
            walk = sorted(added, reverse=True)
            assert walk[0] == root and all((p+1) % q == 0 for p,q in zip(walk,walk[1:]))
            near_nested.append((a,b))
    clique = clique_number(neighbors)
    print(f"Exponents 1..{limit}: {pairs} compatible pairs out of {limit*(limit-1)//2}")
    print(f"After exact support valuations: {admissible} edges. Maximum clique {len(clique)}, witness {clique}")
    possible = {a for a in values if a >= 16 and a not in (17,19,21)}
    unknown = clique_number({a: neighbors[a] & possible for a in possible})
    unknown_pairs = [(a,b) for a,b in combinations(sorted(possible),2) if b in neighbors[a]]
    print(f"Range left by the low-exponent census: {len(unknown_pairs)} edges {unknown_pairs}")
    print(f"Maximum clique in that range: {len(unknown)}, witness {unknown}")
    if check_mixed:
        table = PrimePowers(10000)
        surviving = []
        for a,b in unknown_pairs:
            removed, added = compatible(values[a],values[b])
            if not removed:
                surviving.append((a,b))
                continue
            # Even the weaker search allowing all other primes closes the six
            # mixed pairs through 150.
            counts, hits, _ = search(a,table,{p:1 for p in removed},1)
            print("Mixed-support search",a,b,dict(counts),hits)
            if counts["open"] or hits:
                surviving.append((a,b))
        graph = {a:set() for a in possible}
        for a,b in surviving:
            graph[a].add(b)
            graph[b].add(a)
        print("Surviving pairs",surviving,"maximum clique",len(clique_number(graph)))
        if limit == 150:
            assert surviving == [(29,31),(41,43),(59,61),(77,79),(99,101),(125,127)]
    print(f"Inclusions {nested}; inclusions with b<=2a {near_nested}")
    print(f"Single additions {adjacent}")
    for a,b,expected in [(1,2,[5]),(2,6,[7,13]),(1,6,[5,7,13])]:
        if b <= limit:
            assert compatible(values[a],values[b]) == ([],expected)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("limit", type=int)
    parser.add_argument("--check-mixed", action="store_true")
    args = parser.parse_args()
    if not __debug__ or args.limit < 1:
        raise ValueError("Use a positive upper limit and enable assertions.")
    run(args.limit,args.check_mixed)
