"""Exhaust all prescribed common periods for the nonseed prime orders."""
from argparse import ArgumentParser
from collections import Counter
from math import prod
from pathlib import Path
import json

from outside_seed_census import complete, weight
from seed_prime_orders import primes
from period_mass_bound import SmallPrimes
from check_ternary_closure import certify_primes


def outside_mass_possible(a, bases, trial):
    seed = (1<<a)+1
    rest = seed
    head = set(bases)
    head.update(p for p in trial if seed % p == 0)
    powers = []
    for p in head:
        power = 1
        while rest % p == 0:
            rest //= p
            power *= p
        powers.append(max(power,p))
    # All other primes are larger than 1000. Each uses at least nine bits
    # of log2(rest) and contributes at most 1002/1001 to the abundancy.
    count = (rest.bit_length()-1)//9
    return seed*prod(q+1 for q in powers)*1002**count >= (2<<a)*prod(powers)*1001**count


def run(bound, period_file, seed_file, gp):
    original = json.loads(period_file.read_text())
    menus = {}
    partial = []
    for d in range(bound//2+1,bound+1):
        factors = original[str(d)]
        if factors is None:
            partial.append(d)
            continue
        assert prod(factors)==(1<<d)-1
        menus[d] = sorted(set(factors))
    periods = {p for bases in menus.values() for p in bases}
    certify_primes(periods,gp)
    max_a = max(max(5,2*sum(weight(p) for p in bases)) for bases in menus.values())
    original = json.loads(seed_file.read_text())
    seeds = {}
    for a in range(1,min(max_a,max(map(int,original)))+1):
        factors = original[str(a)]
        assert prod(factors)==(1<<a)+1
        seeds[a] = Counter(factors)
    certify_primes(set().union(*(row.keys() for row in seeds.values())),gp)
    print("Periods", len(menus), "maximum binary ceiling", max_a,
          "period primes",len(periods),flush=True)
    known = {6:1,60:2,90:4,87360:6,146361946186458562560000:2340}
    answers = set()
    if partial:
        sieve = SmallPrimes(100000)
        for d in partial:
            # The full prime pool divides 2^d-1 and can supply at most d
            # binary units. The half-weight inequality thus gives a <= 2d
            # above the independently classified low exponents.
            assert not sieve.possible(d), ("incomplete period",d)
            answers.update(n for n in (6,60,90,87360) if d%known[n]==0)
        print("Partially factored periods closed by integer abundance bounds:",len(partial),flush=True)
    calls = attempts = 0
    tail_tests = 0
    trial = primes(1000)
    for d,bases in menus.items():
        allowed = set(bases)
        budget = sum(weight(p) for p in bases)
        at_period = set()
        for a in range(1,max(5,2*budget)+1):
            if a not in seeds:
                tail_tests += 1
                assert not outside_mass_possible(a,bases,trial), ("seed factorization needed",d,a)
                continue
            seed = seeds[a]
            if a+1 > budget+sum(weight(p) for p in seed if p not in allowed):
                continue
            found, states = complete(a,bases,seed)
            at_period.update(found)
            calls += states
            attempts += 1
        expected = {n for n,period in known.items() if d%period==0}
        assert at_period == expected, (d,at_period,expected)
        answers.update(at_period)
        if d%25==0:
            print(d,"candidate pairs",attempts,"states",calls,flush=True)
    print("Completed periods through",bound,"candidate pairs",attempts,
          "states",calls,"unfactored seeds excluded by abundance",tail_tests,
          "numbers",sorted(answers),flush=True)


if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('bound',type=int)
    parser.add_argument('--periods',type=Path,default=Path('outside-order-factors.json'))
    parser.add_argument('--seeds',type=Path,default=Path('outside-seed-factors.json'))
    parser.add_argument('--gp',default='gp')
    args=parser.parse_args()
    if not __debug__ or args.bound<1:
        raise ValueError("Enable assertions and choose a positive bound.")
    run(args.bound,args.periods,args.seeds,args.gp)
