"""Bound every odd-multiple extension, with no cutoff on its upper exponent."""

import argparse
from fractions import Fraction
from functools import cache
from math import isqrt


@cache
def is_certified_composite(n):
    # A proper divisor or failure of Fermat's theorem proves compositeness.
    for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43):
        if n == p:
            return False
        if n % p == 0 or pow(p,n-1,n) != 1:
            return True
    return False


def exponent_is_prime(t):
    return t >= 2 and all(t % d for d in range(2,isqrt(t)+1))


def path_upper(leaf, steps):
    current = leaf
    contribution = Fraction(0)
    for _ in range(steps):
        contribution += Fraction(1,current+1)
        parent = 2*current-1
        if is_certified_composite(parent):
            return contribution + Fraction(2,8*current-2)
        current = parent
    return contribution + Fraction(2,current-1)


def cannot_extend(a):
    binary = 2**a
    threshold = Fraction(binary-1,binary**2)
    if a >= 3 and a % 2:
        return True
    # The first possible leaf and its smallest parent are compulsory for even a>=6.
    if a >= 6 and (not exponent_is_prime(a+1) or
                   is_certified_composite(2*binary-1) or is_certified_composite(4*binary-3)):
        return True
    end = a+31
    bound = Fraction(0)
    for t in range(a+1,end):
        if t % 2 and exponent_is_prime(t) and not is_certified_composite(2**t-1):
            bound += path_upper(2**t-1,12)
    # Sum 2/(2^t-2) over every t>=end, allowing both parities.
    bound += Fraction(4,2**end-2)
    return bound < threshold


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("limit",type=int)
    args = parser.parse_args()
    if not __debug__ or args.limit < 2:
        raise ValueError("Enable assertions and give an upper limit of at least 2.")
    possible = [a for a in range(2,args.limit+1) if not cannot_extend(a)]
    print("Lower exponents surviving the leaf bound through",args.limit,":",possible)
    assert 2 in possible
