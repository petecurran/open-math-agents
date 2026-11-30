"""Verify fixed-core collision witnesses with integer arithmetic and PARI/GP."""
from argparse import ArgumentParser
import json
from math import isqrt
from pathlib import Path
import subprocess


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def interval_prime(n):
    return n >= 2 and all(n % t for t in range(2, isqrt(n) + 1))


def check_witness(a, target, left, right):
    primes = {target}
    require(target > 3, (a, target))

    def source(path):
        require(path and path[0] in (2, 3), (a, path))
        increment = 2**a + 1 if path[0] == 2 else 3**11 + 1
        for q in path[1:]:
            require(q > 3 and increment % q == 0, (a, path, q))
            primes.add(q)
            increment = q + 1
        return path[-1], increment

    s, x = source(left)
    t, y = source(right)
    if s == t:
        require(x == y and x % target**2 == 0, (a, left, right))
    else:
        require(x % target == 0 and y % target == 0, (a, left, right))
    return primes


def check_primes(values, gp):
    # The mathematical premise is primality. GP's isprime performs proofs.
    # Accept only a complete output with one positive answer for every input.
    program = 'default(parisizemax,1073741824);\n' + '\n'.join(
        f'print(isprime({p}));' for p in sorted(values)
    ) + '\n'
    result = subprocess.run(
        [gp, '-f', '-q', '-s', '192M'], input=program,
        text=True, capture_output=True, check=True,
    )
    require(result.stdout.splitlines() == ['1'] * len(values),
            f'Incomplete or failed prime verification: {result.stderr[-800:]}')


def main():
    arguments = ArgumentParser(description=__doc__)
    arguments.add_argument('--gp', default='gp', help='path to the PARI/GP executable')
    args = arguments.parse_args()
    data = Path(__file__).with_name('eleven-prime-range.json')
    rows = json.loads(data.read_text())
    exponents = [row[0] for row in rows]
    required = [a for a in range(262, 1500) if interval_prime(a) and a not in (1259, 1433)]
    require(exponents == required, 'Incorrect exponent coverage')
    values = set()
    for a, target, left, right in rows:
        values.update(check_witness(a, target, left, right))
    check_primes(values, args.gp)
    print(f'Verified {len(rows)} collision witnesses and {len(values)} distinct primes.')
    print('Remaining odd exponents through 1499 at core 3^11: 1259, 1433.')


if __name__ == '__main__':
    main()
