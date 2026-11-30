"""Enumerate necessary square supports for exactly five squares and four simple primes."""
from fractions import Fraction
from functools import cache
from math import isqrt, prod

CUTOFF = 2000
SCALE = 10**18
SIMPLE = (3,5,7,13)
PRIMES = [p for p in range(2,CUTOFF+1)
          if all(p%d for d in range(2,isqrt(p)+1))]
OPTIONS = [p for p in PRIMES if 11<=p<=1054 and p not in SIMPLE]
REMAINING = [p for p in PRIMES if p>2 and p not in SIMPLE]
BASE = Fraction(128,65)
TAIL = 8*(Fraction(1,CUTOFF**3)+Fraction(1,60*CUTOFF**2))
CUBES = Fraction(sum((SCALE+p**3-1)//p**3 for p in REMAINING),SCALE) + TAIL
START = BASE * Fraction(4097,4096) / (1-CUBES)


def square(p):
    return Fraction(p*p+1,p*p)


def upgrade(p):
    return Fraction(p**3+p,p**3+1)


@cache
def factors(value):
    rest = value
    parts = {}
    for p in PRIMES:
        if p*p>rest:
            break
        while rest%p==0:
            parts[p] = parts.get(p,0)+1
            rest //= p
    if rest>1:
        # Called for increments <=1054^2+1 or a singleton increment.
        assert value<=1054**2+1
        parts[rest] = 1
    return parts


def add(values, new):
    result = dict(values)
    for p,e in new.items():
        result[p] = result.get(p,0)+e
    return result


def feasible(squares, fixed_odd, demand):
    fixed = {**dict.fromkeys(SIMPLE,1), **dict.fromkeys(squares,2)}
    if any(demand.get(p,0)>e for p,e in fixed.items()):
        return False
    # Each forced additional base costs at least one binary factor.
    required = {p for p in demand if p>2 and p not in fixed}
    lower = max(12,demand[2]+len(required)-1)
    multiple = 4 if demand.get(5,0)==1 else 2
    low_a = multiple*((lower+multiple-1)//multiple)
    while fixed_odd*Fraction(2**low_a+1,2**low_a)>=2:
        # There are further forced bases outside the known odd components.
        assert required
        low_a += multiple
    critical = [(p**(e-demand.get(p,0)+1)) for p,e in fixed.items()]
    allowance = TAIL
    bucket = 0
    for p in REMAINING:
        if p in fixed:
            continue
        q = p**max(3,demand.get(p,0))
        # Every rejected candidate must either be absent or have a higher exponent.
        # A finite cutoff here weakens the bound but leaves all exponents covered.
        while q<10**20 and (any((q+1)%d==0 for d in critical)
                             or fixed_odd.numerator*(q+1)>=2*fixed_odd.denominator*q):
            q *= p
        bucket += (SCALE+q-1)//q
    allowance += Fraction(bucket,SCALE)
    return fixed_odd * Fraction(2**low_a+1,2**low_a) >= 2*(1-allowance)


def enumerate_supports():
    demand = {}
    for p in SIMPLE:
        demand = add(demand,factors(p+1))
    found = []
    checks = 0

    def visit(squares, start, odd, gain, spend):
        nonlocal checks
        left = 5-len(squares)
        if left==0:
            checks += 1
            if feasible(squares,odd,spend):
                found.append(squares)
            return
        for i in range(start,len(OPTIONS)-left+1):
            # This optimal completion bound decreases with i.
            if START*gain*prod(upgrade(q) for q in OPTIONS[i:i+left])<2:
                break
            p = OPTIONS[i]
            updated = odd*square(p)
            if updated>=2:
                continue
            use = add(spend,factors(p*p+1))
            if any(use.get(q,0)>1 for q in SIMPLE):
                continue
            visit(squares+(p,),i+1,updated,gain*upgrade(p),use)

    # Enumerate from the empty tuple, including supports initially omitting 11.
    visit((),0,BASE,Fraction(1),demand)
    return checks, found


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    checks, found = enumerate_supports()
    print(checks,'complete supports tested after pruning')
    pairs={(s[:4]) for s in found}
    print('first four',sorted(pairs))
    print(len(found),'remaining fifth bases',[s[-1] for s in found])
