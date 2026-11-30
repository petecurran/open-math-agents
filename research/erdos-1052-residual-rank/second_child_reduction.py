"""Refine the two surviving ordinary prefixes by checking the next full component."""
from argparse import ArgumentParser
from pathlib import Path
from small_child_reduction import classify, relaxed_base


def verify(binary):
    assert 1 + 2**127 < 2**129
    count = 0
    for y in (5,11):
        candidates = [4**t*y-1 for t in range(1,40) if relaxed_base(4**t*y-1)]
        for z in candidates:
            if z in (19,79,43):
                k = 31 if z==19 else 24
                assert classify(binary,0,y,k+15,k,second=z)
                continue
            assert classify(binary,0,y,25,10,second=z)
            ds = [d for d in range(5,1029,2) if d%3 and d not in (y,z)]
            count += len(ds)
            for h,k in ((22,14),(40,28),(68,50),(95,78),(108,92)):
                ds = [d for d in ds if not classify(binary,d,y,h,k,second=z)]
                if not ds:
                    break
            # All actual decisions use k <= 78, for the small-a argument.
            assert not ds and k<=78,(y,z,k,ds)
        print(f'y={y}: {len(candidates)} candidates checked, including the surviving prefixes.',flush=True)
    assert 2*((2**77+1)*1028**12+1) < 2**207
    print(count,'bounded register choices excluded for the other prefixes.')


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('binary',type=Path)
    assert __debug__
    verify(parser.parse_args().binary.resolve())
