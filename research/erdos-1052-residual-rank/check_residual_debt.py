"""Check the prime split and the exact two-unknown case on known positive inputs."""
from argparse import ArgumentParser
from itertools import combinations_with_replacement
from math import prod
from pathlib import Path

from residual_prime_debt import DebtSieve, coprime_parts, progression_divisor, pure_or_neighbor
from three_unknown_census import controls


def check(executable):
    sieve = DebtSieve(executable.resolve(),97)
    primes = (3,5,31,97,101,103,107,137)
    cases = 0
    try:
        for k in range(4):
            for factors in combinations_with_replacement(primes,k):
                n = prod(p**(1+(i%2)) for i,p in enumerate(factors))
                small, minimum = sieve.split(n)
                large = {p for p in factors if p>97}
                assert small == {p for p in factors if p<=97}
                assert int(bool(large)) <= minimum <= len(large)
                cases += 1
        assert sieve.split(101*103)[1] == 2
        assert sieve.split(101**6)[1] == 1
    finally:
        sieve.close()
    assert pure_or_neighbor(101**5,47,1000) == ({101},set())
    assert pure_or_neighbor(211*53**6,47,1000) == (set(),{(211,53)})
    assert pure_or_neighbor(401*67**2,47,1000) == (set(),{(401,67)})
    assert pure_or_neighbor(101*103,47,1000) == (set(),set())
    assert coprime_parts(5**2*7*11,{0:5*7-1,1:5*11-1,2:24}) == [5,7,11]
    assert progression_divisor(97*193,32,80,180) == 97
    assert progression_divisor(97*193,32,80,90) == 0
    controls()
    print("Exact primorial and distinct-factor checks",cases,flush=True)


if __name__ == "__main__":
    parser=ArgumentParser()
    parser.add_argument("--debt-checker",required=True,type=Path)
    args=parser.parse_args()
    if not __debug__:
        raise ValueError("Enable assertions.")
    check(args.debt_checker)
