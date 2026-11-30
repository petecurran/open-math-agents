"""Enumerate required Fermat divisors in the 72-bit interval."""
from argparse import ArgumentParser
from math import isqrt


def possible(k, bits):
    stride = 1 << (k+2)
    first = 1+stride*(1 if stride%3 == 1 else 2)
    stride *= 3
    count = len(range(first, 1 << bits, stride))
    # For the supported range all candidates exceed the sieve primes.
    assert first > 251
    sieve = bytearray([1])*count
    for p in range(5, 252, 2):
        if any(p%j == 0 for j in range(2, isqrt(p)+1)):
            continue
        start = (-first*pow(stride, -1, p))%p
        sieve[start::p] = bytes(len(range(start, count, p)))
    return [first+i*stride for i, allowed in enumerate(sieve)
            if allowed and pow(2, 1 << k, first+i*stride) == first+i*stride-1]


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('first', type=int)
    ap.add_argument('last', type=int)
    ap.add_argument('--bits', type=int, default=72)
    args = ap.parse_args()
    assert 6 <= args.first <= args.last and args.bits-args.first <= 28
    for k in reversed(range(args.first, args.last+1)):
        print(k, possible(k, args.bits), flush=True)
