"""Upper bounds allocating a finite core capacity across the unfinished paths."""
from fractions import Fraction as F
from functools import cache

from core_frontier import PATH_SCALE, divisors, extension_bound, missing_leaves, plausible_prime, tail_weight


@cache
def one_leaf_loss(d, limit):
    power = 2*d
    power <<= ((limit+1)//power).bit_length()
    for _ in range(30):
        if plausible_prime(power-1):
            return F(tail_weight(power-1), PATH_SCALE*power)
        power *= 2
    return F(2, power)


@cache
def non_mersenne_loss(cap, limit):
    # Each leaf with q+1 = 2^j*d, d>1 costs its own factor d of cap.
    return max((one_leaf_loss(d, limit) + non_mersenne_loss(cap//d, limit)
                for d in divisors(cap) if d > 1), default=F(0))


@cache
def leaf_loss(cap, limit):
    return min(missing_leaves(cap, limit, True),
               missing_leaves(1, limit, True) + non_mersenne_loss(cap, limit))


def can_reach_two(low, roots, omit, tree, cap, limit):
    # Charge only the first hidden vertex of each path. Its later vertices
    # are already covered by the unrestricted path estimate.
    costs = {}
    for d in divisors(cap):
        loss = leaf_loss(d, limit)
        if loss >= 1:
            return True
        costs[d] = 1/(1-loss)
    for r in roots:
        if r == omit:
            continue
        terminal = min(tree[r][1])
        other = tuple(sorted(t for t in roots if min(tree[t][1]) > terminal))
        parents = {d: extension_bound(r, other, d, limit) for d in divisors(cap)}
        costs = {d: max(parents[t]*costs[d//t] for t in divisors(d)) for d in divisors(cap)}
    return low*costs[cap] >= 2
