"""Exact interval cover when one odd prime can occur to an unbounded exponent."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from heapq import heappop, heappush
from itertools import combinations
from math import prod

from core_frontier import configurations, divisors, plausible_prime, prime


@cache
def labels(cap, maximum, repeat):
    out = []
    for cost in divisors(cap):
        value = cost
        while value <= maximum:
            out.append((value, cost))
            if repeat is None:
                break
            value *= repeat
    return tuple(sorted(out))


def permitted(x):
    # The supplier of 3, when present, is handled separately.
    return x >= 7 and x % 3 == 1


def possible_vertex(x):
    if x < 318665857834031151167461:
        return prime(x)
    # Admitting a composite as an extra vertex enlarges the enumeration.
    # The unique-representation assertion below checks for ambiguity.
    return plausible_prime(x)


def profiles(cap, limit, previous, initial, repeat=17):
    forest = dict(initial)
    known = sorted(forest)
    queue = []
    def offer(product, children, spent):
        bound = (limit + 1) // (2 * product)
        for label, cost in labels(cap // spent, bound, repeat):
            n = 2 * label * product
            while n <= limit + 1:
                x = n - 1
                if x > previous and permitted(x) and x != repeat and possible_vertex(x):
                    heappush(queue, (x, children, spent * cost))
                n *= 2
    def subsets(product, children, used, spent, start):
        offer(product, children, spent)
        bound = (limit + 1) // (2 * product)
        for i in range(start, len(known)):
            child = known[i]
            if child > bound:
                break
            nodes, _, cost, _ = forest[child]
            if not used & nodes and cap % (spent * cost) == 0:
                subsets(product * child, children + (child,), used | nodes, spent * cost, i + 1)
    subsets(1, (), frozenset(), 1, 0)
    while queue:
        x, children, spent = heappop(queue)
        assert x not in forest
        nodes = frozenset({x}).union(*(forest[t][0] for t in children))
        leaves = frozenset().union(*(forest[t][1] for t in children)) if children else frozenset({x})
        value = prod(F(t + 1, t) for t in nodes)
        forest[x] = nodes, leaves, spent, value
        subsets(x, (x,), nodes, spent, 0)
        known.append(x)
    return forest


@cache
def omitted(cap, limit, repeat=17):
    loss = F(0)
    for w in divisors(cap):
        d = w
        while d <= (limit + 1) ** 2:
            n = 2 * d
            while n - 1 <= limit:
                n *= 2
            for _ in range(24):
                x = n - 1
                if permitted(x) and plausible_prime(x):
                    loss += F(2, n)
                n *= 2
            loss += F(4, n)
            if repeat is None:
                break
            d *= repeat
        # Sum 2/(2^u d repeat^j) over every u>=1 and j>=0.
        if repeat is not None:
            loss += F(2 * repeat, (repeat - 1) * d)
    return loss


def parent_bound(r, roots, forest, cap, limit, repeat=17):
    best = 2 * r * (limit + 1) - 1
    terminal = min(forest[r][1])
    other = [t for t in roots if min(forest[t][1]) > terminal]
    for count in range(len(other) + 1):
        for sub in combinations(other, count):
            base = 2 * r * prod(sub)
            for label, _ in labels(cap, best // base, repeat):
                n = base * label
                while n - 1 <= limit:
                    n *= 2
                while n - 1 < best:
                    if permitted(n - 1) and plausible_prime(n - 1):
                        best = n - 1
                        break
                    n *= 2
    return best


def run(supplier, limits, amin=80, emin=32, repeat=17, supplier_paid=False, extra_factor=F(1)):
    # A positive supplier is a fixed simple prime whose shift supplies 3.
    # 1 means the binary component supplies 3. 0 means 3 is absent.
    fixed = {3} if supplier else set()
    top = set()
    if supplier > 1:
        top.add(supplier)
    cap = supplier if supplier > 1 and not supplier_paid else 1
    from quant_replay import odd, fac
    todo = list(top)
    while todo:
        x = todo.pop()
        if x in fixed or (x != supplier and (not permitted(x) or not prime(x))):
            return []
        fixed.add(x)
        for p, e in Counter(fac(odd(x + 1))).items():
            if p == repeat or (p == 3 and x == supplier and e == 1):
                continue
            if p == supplier or e != 1 or p in top:
                return []
            todo.append(p)
    lower = prod(F(p + 1, p) for p in fixed)
    gap = 1 + F(1, repeat ** emin) if repeat else F(1)
    top_factor = gap * (1 + F(1, 2 ** amin)) * extra_factor
    old = [()]
    records = {}
    previous = 0
    for limit in limits:
        new = []
        next_records = {}
        for prior in old:
            tree = profiles(cap, limit, previous, {r: records[r] for r in prior}, repeat)
            for roots, left, abundance in configurations(tree, prior, previous, cap, fixed, limit):
                low = abundance * lower
                if low >= 2:
                    continue
                loss = omitted(left, limit, repeat)
                if loss < 1:
                    high = low * top_factor / (1 - loss)
                    rough = prod(F(y + 1, y - 1) for r in roots for y in (max(limit + 1, 2 * r - 1),))
                    if high * rough < 2:
                        continue
                    upper = high * prod(F(y + 1, y - 1) for r in roots
                                        for y in (parent_bound(r, roots, tree, left, limit, repeat),))
                    if upper < 2:
                        continue
                new.append(roots)
                next_records.update((r, tree[r]) for r in roots)
        print(repeat, supplier, limit, len(new), flush=True)
        if not new:
            return []
        old, previous, records = new, limit, next_records
    return old
