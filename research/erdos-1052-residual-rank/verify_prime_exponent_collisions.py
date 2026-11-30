"""Check unconditional lower bounds on the count of repeated odd primes."""
from argparse import ArgumentParser
import json
from pathlib import Path
from verify_eleven_prime_range import check_primes, require


def obligation(d, p, left, right):
    def walk(path):
        value = 2**d + 1
        source = 2
        for q in path:
            require(q > 2 and value % q == 0, (d, path, q))
            source, value = q, q + 1
        return source, value

    require(p > 2, (d, p))
    s, x = walk(left)
    t, y = walk(right)
    if s == t:
        require(x == y and x % p**2 == 0, (d, p, s))
    else:
        require(x % p == 0 and y % p == 0, (d, p, s, t))
    return frozenset([p, *left, *right])


def can_cover(sets, remaining):
    if not sets:
        return True
    if not remaining:
        return False
    shortest = min(sets, key=len)
    return any(can_cover([s for s in sets if p not in s], remaining - 1) for p in shortest)


def main():
    arguments = ArgumentParser(description=__doc__)
    arguments.add_argument('--gp', default='gp')
    args = arguments.parse_args()
    rows = json.loads(Path(__file__).with_name('prime-exponent-collisions.json').read_text())
    expected = [(83,4),(397,4),(523,7),(881,4),(929,6),(1181,4),(1201,4),(1289,4),(1361,6)]
    require([(d,k) for d,k,_ in rows] == expected, 'Incorrect list of bounds')
    primes = set()
    for d, bound, cases in rows:
        labels = [obligation(d, p, r, t) for p, r, t in cases]
        require(not can_cover(labels, bound-1), (d, bound))
        primes.update([d, *set().union(*labels)])
    check_primes(primes, args.gp)
    for d, bound in expected:
        print(f'Odd multiple of {d}: at least {bound} distinct repeated odd primes.')


if __name__ == '__main__':
    main()
