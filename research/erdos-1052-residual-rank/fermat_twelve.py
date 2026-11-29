"""Six disjoint witnesses to repeated odd prime factors at binary height twelve."""
from collections import Counter
from math import prod
from certified_factors import factor, proven_prime

Q = 568630647535356955169033410940867804839360742060818433
U = 46176236848891833633931122622412397086497
V = 2097203962616578873373200228104841361
W = 5068742999444171938488276379

PATHS = (
    ((114689, 3), (114689, 3823, 239, 3)),
    ((26017793, 43801, 11), (26017793, 43801, 11)),
    ((63766529, 5), (63766529, 708517, 354259, 5)),
    ((190274191361, 10570788409, 7), (190274191361, 10570788409, 13, 7)),
    ((1256132134125569, 7438456411, 1859614103, 77483921, 5737, 19),
     (1256132134125569, 7438456411, 1859614103, 77483921, 5737, 151, 19)),
    ((Q, U, 101, 17), (Q, U, V, W, 700394419550963, 17)),
)


def minimum_core(roots):
    # Process larger demands first. A shift at q can demand only smaller primes.
    pending = set(roots)
    graph = {}
    while pending:
        q = pending.pop()
        if q in graph:
            continue
        odd_part = (q+1) // ((q+1) & -(q+1))
        graph[q] = Counter(factor(odd_part))
        pending.update(graph[q])
    primes = sorted(graph, reverse=True)
    assert all(r < q for q, factors in graph.items() for r in factors)
    position = {p: i for i, p in enumerate(primes)}
    children = [[(position[r], e) for r, e in graph[p].items()] for p in primes]
    demand = [int(q in roots) for q in primes]
    # Declaring every starting prime repeated is feasible in this relaxation.
    best = prod(roots)**2

    def visit(i, cost):
        nonlocal best
        if cost >= best:
            return
        while i < len(primes) and demand[i] == 0:
            i += 1
        if i == len(primes):
            best = cost
            return
        if demand[i] >= 2:
            # Its full demanded power was charged when the demand was raised.
            visit(i+1, cost)
            return
        simple_cost = cost
        for j, e in children[i]:
            old = demand[j]
            demand[j] += e
            if demand[j] >= 2:
                charged_exponent = e if old >= 2 else demand[j]
                simple_cost *= primes[j] ** charged_exponent
        visit(i+1, simple_cost)
        for j, e in children[i]:
            demand[j] -= e
        visit(i+1, cost * primes[i]**2)

    visit(0, 1)
    return best


def verify():
    used = set()
    minima = []
    for left, right in PATHS:
        assert left[0] == right[0] and left[-1] == right[-1]
        root, end = left[0], left[-1]
        assert pow(2, 4096, root) == root - 1
        vertices = set(left) | set(right)
        assert not (vertices & used)
        used.update(vertices)
        minima.append(min(vertices))
        for q in vertices:
            assert q > 2 and proven_prime(q)
        for path in (left, right):
            assert all((q+1) % child == 0 for q, child in zip(path, path[1:]))
        if left[-2] == right[-2]:
            assert (left[-2]+1) % (end*end) == 0
    assert len(PATHS) == 6
    print('Disjoint sets of repeated-prime alternatives:', len(PATHS))
    assert prod(minima)**2 == 139177494225
    bound = minimum_core({left[0] for left, right in PATHS})
    assert bound == 50960823354588263524442762896776041821426264535395091199879476806640625
    print('Lower bound on the repeated odd core:', bound)


if __name__ == '__main__':
    verify()
