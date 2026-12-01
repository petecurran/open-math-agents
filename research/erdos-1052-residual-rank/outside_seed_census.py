"""Classify unitary perfect numbers whose nonseed odd primes are at most a fixed bound."""

from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import product
from math import prod
from pathlib import Path
import json

from check_ternary_closure import certify_primes
from seed_prime_orders import order, primes


def weight(n):
    return ((n+1) & -(n+1)).bit_length()-1


@cache
def lift(p, r):
    v = r
    while pow(p, r-1, v*r) == 1:
        v *= r
    return v


@cache
def first_half_order(residue, r, limit):
    if residue == 0:
        return 0
    for e in range(1, min(limit, (r-1)//2)+1):
        if (r-1) % (2*e) == 0 and pow(residue, e, r) == r-1:
            return e
    return 0


def menu(p, bases, check_all=False):
    c = (1 << weight(p))*prod(lift(p,r) for r in bases if r != p)
    limit = max(6, 2*c.bit_length())
    offered = {1}
    for r in bases:
        if p == r:
            continue
        e = first_half_order(p % r, r, min(limit,(r-1)//2))
        if e:
            offered.add(e)
    def options(es):
        answer = []
        for e in sorted(es):
            value = p**e+1
            twos = (value & -value).bit_length()-1
            value >>= twos
            changes = {2:twos, p:-e}
            for r in bases:
                if value == 1:
                    break
                if value % r:
                    continue
                k = 0
                while value % r == 0:
                    value //= r
                    k += 1
                changes[r] = k
            if value == 1:
                answer.append((e, changes))
        return answer
    result = options(offered)
    if check_all:
        assert result == options(range(1,limit+1))
    return result


def complete(a, small, seed, direct=False):
    bases = sorted(set(small) | seed.keys())
    lowest = [p**max(1,seed.get(p,0)) for p in bases]
    if ((1<<a)+1)*prod(q+1 for q in lowest) < (2<<a)*prod(lowest):
        return set(), 0
    by_base = {}
    for p in sorted(bases, key=lambda p: (p not in seed, -p)):
        choices = [(e, delta) for e,delta in menu(p,bases,direct)
                   if e >= seed.get(p,0) and delta[2] <= a+1]
        if p not in seed:
            choices.insert(0,(0,{}))
        if not choices:
            return set(), 0
        by_base[p] = choices
    coordinates = [2,*bases]
    target = [a+1,*(-seed.get(p,0) for p in bases)]
    domains = [[(e, tuple(delta.get(q,0) for q in coordinates)) for e,delta in by_base[p]]
               for p in bases]
    active = [[j for j in range(len(coordinates)) if any(v[j] for _,v in choices)]
              for choices in domains]
    answers = set()
    states = 0
    def solve(choices):
        nonlocal states
        states += 1
        while True:
            sum_lo = [0]*len(coordinates)
            sum_hi = [0]*len(coordinates)
            intervals = []
            for indices, parts in zip(active, choices):
                local = []
                for j in indices:
                    values = [v[j] for _,v in parts]
                    low, high = min(values), max(values)
                    local.append((j,low,high))
                    sum_lo[j] += low
                    sum_hi[j] += high
                intervals.append(local)
            if any(t < m or t > M for t,m,M in zip(target,sum_lo,sum_hi)):
                return
            revised = []
            changed = False
            for parts, local in zip(choices, intervals):
                if len(parts) == 1:
                    revised.append(parts)
                    continue
                bounds = [(j,target[j]-sum_hi[j]+hi,target[j]-sum_lo[j]+lo) for j,lo,hi in local]
                kept = [(e,v) for e,v in parts if all(l<=v[j]<=u for j,l,u in bounds)]
                if not kept:
                    return
                changed |= len(kept) < len(parts)
                revised.append(kept)
            choices = revised
            if not changed:
                break
        undecided = [i for i,parts in enumerate(choices) if len(parts)>1]
        if not undecided:
            fs = [(p,parts[0][0]) for p,parts in zip(bases,choices) if parts[0][0]]
            n = (1 << a)*prod(p**e for p,e in fs)
            assert ((1<<a)+1)*prod(p**e+1 for p,e in fs) == 2*n
            answers.add(n)
            return
        i = min(undecided, key=lambda j: (len(choices[j]), -int(bases[j] in seed), j))
        for value in choices[i]:
            new = choices.copy()
            new[i] = [value]
            solve(new)
    solve(domains)
    if direct:
        brute = set()
        for choices in product(*(by_base[p] for p in bases)):
            powers = [p**e for p,(e,_) in zip(bases,choices) if e]
            n = (1 << a)*prod(powers)
            if ((1<<a)+1)*prod(x+1 for x in powers) == 2*n:
                brute.add(n)
        assert answers == brute
    return answers, states


def run(bound, path, gp, order_file=None):
    if order_file is None:
        small = primes(bound)
    else:
        order_rows = json.loads(order_file.read_text())
        small = set()
        for d in range(1,bound+1):
            values = order_rows[str(d)]
            assert prod(values) == (1 << d)-1
            small.update(values)
        certify_primes(small, gp)
        small = sorted(small)
    budget = sum(weight(p) for p in small)
    limit = max(5,2*budget)
    for m in range(3,12):
        extra = sum(weight(p) for p in primes((1<<m)-1) if p not in small and order(p)%2==0)
        limit = min(limit, m*(budget+extra-1)//(m-2))
    rows = {int(a): lst for a,lst in json.loads(path.read_text()).items() if int(a)<=limit}
    assert set(rows) == set(range(1,limit+1))
    for a,lst in rows.items():
        assert prod(lst) == (1 << a)+1
    distinct = set(p for lst in rows.values() for p in lst)
    certify_primes(distinct,gp)
    print("Nonseed", "order" if order_file else "prime", "bound",bound,"binary ceiling",
          limit,"certified primes",len(distinct),flush=True)
    answers = set()
    visited = attempts = 0
    for a,lst in sorted(rows.items()):
        seed = Counter(lst)
        if a+1 > sum(weight(p) for p in set(small)|seed.keys()):
            continue
        hits, states = complete(a,small,seed,direct=bound<=7)
        answers.update(hits)
        visited += states
        attempts += 1
        if a % 10 == 0 or hits:
            print(a, "solutions",sorted(hits),"total states",visited,flush=True)
    known = [6,60,90,87360,146361946186458562560000]
    maxima = [0,2,4,3,156] if order_file else [1,3,5,7,313]
    needed = [n for n,maximum in zip(known,maxima) if maximum<=bound]
    assert set(needed).issubset(answers)
    print("Finished", bound, "binary exponents tested", attempts,"states",visited,
          "solutions",sorted(answers),flush=True)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("bound", type=int)
    parser.add_argument("--gp", default="gp")
    parser.add_argument("--seeds", type=Path, default=Path("outside-seed-factors.json"))
    parser.add_argument("--order-file", type=Path, help="Bound nonseed orders using these Mersenne factorizations.")
    args = parser.parse_args()
    if not __debug__ or args.bound < 1:
        raise ValueError("Enable assertions and set a positive bound.")
    run(args.bound,args.seeds,args.gp,args.order_file)
