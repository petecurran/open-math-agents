"""Exclude 3 from the binary exponent in both unresolved even cases at d=9."""
from argparse import ArgumentParser
from math import gcd, isqrt
from pathlib import Path
from missing_factor_paths import predecessor
from large_three_registers import closes


def replay(binary):
    for j, steps, divisor in ((1,1,113),(2,1,73),(3,1,17),(4,1,641),(5,7,169)):
        x = 241**(1 << j)
        for _ in range(steps):
            x = predecessor(x)
            assert x > 9
        assert x % divisor == 0 and x//divisor > 1 and gcd(x//divisor, divisor) == 1
    witnesses = ((2,7),(3,23),(2,7),(2,79),(2,7),(4,167),(2,7),(3,53),
                 (2,7),(2,19),(2,7),(3,23),(2,7),(7,13),(2,7))
    for j, (i, ell) in enumerate(witnesses, 6):
        assert all(ell%p for p in range(2,isqrt(ell)+1))
        assert i < j+4 and (1 << j)*7-i > ell.bit_length()
        # Numerator of the i-th ordinary single shift, prior to removal of 2^i.
        v = (pow(241,1 << j,ell*ell) + (1 << i)-1) % (ell*ell)
        assert v%ell == 0 and v != 0
    assert {pow(2,i,13) for i in range(1,13)} == set(range(1,13))
    assert pow(241,4,13) != 1 and (241*241-1) % 64 == 32
    assert (1 << 21)*7 > 24+4
    for k, paths, height in ((1,((5,),(7,13)),110), (2,((17,),(31,61,121,241)),93)):
        for path in paths:
            assert predecessor(path[0]) in (1,3,9)
            assert all(predecessor(q)==p for p,q in zip(path,path[1:]))
        assert closes(binary, 9, paths, heights=(height,)) == height
        print('Excluded 3 dividing the odd part at valuation',k,'and height',height)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    args = parser.parse_args()
    assert __debug__
    replay(args.binary.resolve())
