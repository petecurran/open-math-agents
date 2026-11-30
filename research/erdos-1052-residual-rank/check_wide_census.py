"""Independent predecessor topology and high-precision check for three fixed roots."""
from argparse import ArgumentParser
from pathlib import Path

from accurate_register_graph import check
from large_three_registers import closes
from mersenne_terminal_choices import route
from other_register_mass import relaxed_base


def topology(height, d, forbidden):
    layer = {1, 3, d}
    while layer:
        following = set()
        for x in layer:
            for j in range(1, height+2):
                q = (x << j)-1
                if q >= 1 << height:
                    break
                if q <= 3 or q == d or q%3 == 0:
                    continue
                p = relaxed_base(q)
                if not p or p in forbidden:
                    continue
                yield q, p, x
                if d%p:
                    following.add(q)
        layer = following


def replay(ordinary, gmp_topology, gmp_search, clang_search):
    for d, p in ((1143,127), (10287,127), (1572861,524287)):
        # Each d contains precisely one copy of p, a Mersenne prime >3.
        assert d%p == 0 and (d//p)%p and not p & (p+1)
        e = 1
        while p**e < 1 << 125:
            path = route(p,e,d)
            if path is not None:
                paid = int(((path[0]+1)//((path[0]+1) & -(path[0]+1))) == d)
                assert closes(ordinary,d,(path,),e-paid), (d,e,path)
            e += 1
        for construct, search in ((gmp_topology,gmp_search),(topology,clang_search)):
            result, count = check(construct, search, d, 125, absent=(p,))
            assert result,(d,count)
            print(d, count, 'excluded at height 125',flush=True)


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    for arg in ('ordinary','topology','gmp','clang'):
        ap.add_argument(arg, type=Path)
    args = ap.parse_args()
    assert __debug__
    replay(*(value.resolve() for value in vars(args).values()))
