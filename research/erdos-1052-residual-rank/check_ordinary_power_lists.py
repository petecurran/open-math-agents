"""Compare the two traversals, testing path coprimality on the relaxed traversal."""
from argparse import ArgumentParser
from math import gcd
from pathlib import Path


def path_ok(q):
    product = 1
    while q > 3:
        if gcd(product, q) != 1:
            return False
        product *= q
        y = q+1
        q = y // (y & -y)
    return q in (1, 3)


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('first', type=Path)
    ap.add_argument('second', type=Path)
    args = ap.parse_args()
    a, b = args.first.read_text().splitlines(), args.second.read_text().splitlines()
    assert a[-1].startswith('Height 1200 nodes ') and b[-1].startswith('Checked height 1200 nodes ')
    first = {int(line.split()[1]) for line in a[:-1]}
    relaxed = {int(line) for line in b[:-1]}
    assert first == {q for q in relaxed if path_ok(q)} == {25, 121, 343, 19321, 32761}
    assert relaxed-first == {49, 625}
    print('Both traversals leave',sorted(first),'; repeated bases remove 49 and 625.')
