"""Exact reciprocal-sum bounds for odd primes outside the simple seed primes."""
from fractions import Fraction as F
from itertools import combinations

from exceptional_seed_bases import BINARY, check_pair, gain, geometric, primes


def one_head(tail_smooth, tail_gain):
    # The rows cover smallest exception 5, at least 7, outside 3, and repeated seed 3.
    rows = [(5, F(3, 4), F(8, 5), F(1, 10)),
            (7, F(3, 4), F(32, 21), F(0)),
            (3, F(1, 2), F(4, 3), F(0)),
            (3, F(3, 4), F(10, 9), F(1, 6))]
    upper = []
    for p, coefficient, head_gain, removed in rows:
        mass = coefficient * (geometric(p) * tail_smooth - 1) - removed
        assert mass < 1
        upper.append(BINARY * head_gain * tail_gain / (1 - mass))
    return max(upper)


def audit(denominator):
    tail = geometric(denominator)
    assert one_head(geometric(313) * tail, gain(313) * tail) < 2
    remaining = []
    for p, t in combinations(primes(312), 2):
        forced, profiles = check_pair(p, t, denominator)
        assert not forced
        remaining.extend(row[:5] for row in profiles)
    assert remaining == [(3, 7, 1, 1, 1)]
    return remaining


def special_profile(denominator, has_thirteen):
    tail = geometric(denominator)
    extra = F(1) if has_thirteen else F(8, 7)
    mass = extra * (tail - 1) / 2
    head = gain(3) * gain(5) * gain(7)
    if has_thirteen:
        head *= gain(13)
    return BINARY * head * tail / (1 - mass)


if __name__ == '__main__':
    if not __debug__:
        raise ValueError("Enable assertions.")
    first = one_head(geometric(19), geometric(19))
    assert first < 2
    print("After the first base, denominator 19 gives upper gain", first)
    for d in (20, 98):
        profile = audit(d)
        absent, present = (special_profile(d, flag) for flag in (False, True))
        assert absent < 2
        if d == 98:
            assert present < 2
        print(d, "remaining profile", profile, "without and with 13", absent, present)
