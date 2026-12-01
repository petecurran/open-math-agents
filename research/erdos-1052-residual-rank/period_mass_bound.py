"""Bound abundancy for a common outside period using only its small factors."""
from functools import cache
from math import gcd, isqrt, prod


class SmallPrimes:
    def __init__(self, limit):
        self.limit = limit
        self.bits = (limit + 1).bit_length() - 1
        flags = bytearray([1]) * (limit + 1)
        for k in range(2, isqrt(limit) + 1):
            if flags[k]:
                flags[k*k::k] = bytes((limit - k*k)//k + 1)
        level = [p for p in range(3, limit + 1, 2) if flags[p]]
        self.levels = [level]
        while len(level) > 1:
            level = [prod(level[i:i+2]) for i in range(0, len(level), 2)]
            self.levels.append(level)

    def split(self, n):
        """Return the exact small prime powers and the unfactored remainder."""
        small = []

        def visit(divisor, level, i):
            if divisor == 1:
                return
            if level == 0:
                small.append(divisor)
                return
            children = self.levels[level - 1]
            left = gcd(divisor, children[2*i])
            visit(left, level - 1, 2*i)
            visit(divisor // left, level - 1, 2*i + 1)

        visit(gcd(n, self.levels[-1][0]), len(self.levels) - 1, 0)
        powers = {}
        for p in small:
            power = 1
            while n % p == 0:
                n //= p
                power *= p
            powers[p] = power
        return powers, n

    @cache
    def seed(self, a):
        s = (1 << a) + 1
        powers, rest = self.split(s)
        numerator = s * prod(x + 1 for x in powers.values())
        denominator = (2 << a) * prod(powers.values())
        return powers, rest, numerator, denominator

    @cache
    def correction(self, count):
        return (self.limit + 2)**count, (self.limit + 1)**count

    def possible(self, d):
        outside, remainder = self.split((1 << d) - 1)
        candidates = []
        for a in range(16, 2*d + 1):
            if a in (17, 19, 21, 23):
                continue
            seed, rest, num, den = self.seed(a)
            count = ((remainder*rest).bit_length() - 1) // self.bits
            tail_num, tail_den = self.correction(count)
            extra = [p for p in outside if p not in seed]
            if num*prod(p+1 for p in extra)*tail_num >= den*prod(extra)*tail_den:
                candidates.append(a)
        return candidates
