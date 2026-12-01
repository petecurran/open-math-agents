"""Check the exact decompositions behind the smooth-part and seed-overlap bounds."""
from collections import Counter
from functools import cache
from math import gcd, isqrt, prod

from outside_prime_growth import KNOWN
from semismooth_successors import odd_primes


@cache
def divisors(n):
    low = [d for d in range(1,isqrt(n)+1) if n%d == 0]
    return tuple(low + [n//d for d in reversed(low) if d*d != n])


@cache
def cyclotomic(b,m):
    proper = prod(cyclotomic(b,d) for d in divisors(m) if d<m)
    value,remainder = divmod(b**m-1,proper)
    assert not remainder
    return value


def valuation(n,p):
    assert n > 0
    k = 0
    while n%p==0:
        n //= p
        k += 1
    return k


def check_orders():
    primes = [2,*odd_primes(160)]
    roots = total = nonprimitive = 0
    for e in range(1,181):
        indices = {2*e//d for d in divisors(e) if d%2}
        degrees = Counter(2*e//gcd(j,2*e) for j in range(1,2*e,2))
        assert set(degrees)==indices and sum(degrees.values())==e
        assert all(degrees[m]==sum(gcd(j,m)==1 for j in range(1,m+1)) for m in indices)
        roots += e
        for b in (2,3,5,17,499):
            assert prod(cyclotomic(b,m) for m in indices) == b**e+1
            total += 1
            for m in indices:
                if m<=12:
                    continue
                for r in primes:
                    k = valuation(cyclotomic(b,m),r)
                    if not k:
                        continue
                    if (r-1)%m:
                        assert k==1 and m%r==0
                        nonprimitive += 1
                    else:
                        # Primes in the retained order classes need no bound on multiplicity.
                        assert pow(b,m,r)==1
    print('Checked odd-index assignments',roots,'cyclotomic products',total,
          'exceptional small-prime occurrences',nonprimitive)


def overlap_control():
    # Check the exact prime-power estimates for the part supported on both successors.
    checked = 0
    high_lift = False
    for b in (3,5,11,17,499):
        for e in range(1,25):
            successor = b**e+1
            for a in range(1,49):
                seed = 2**a+1
                common = gcd(seed,successor)
                if common == 1:
                    continue
                # All shared primes divide this gcd; its size is small in these finite controls.
                tail = common
                primes = []
                d = 3
                while d*d <= tail:
                    if tail%d==0:
                        primes.append(d)
                        while tail%d==0:
                            tail//=d
                    d += 2
                if tail>1:
                    primes.append(tail)
                for r in primes:
                    need = valuation(successor,r)
                    lift = need-valuation(e,r)
                    assert lift>=1 and lift==valuation(pow(b,r-1,r**(need+2))-1,r)
                    high_lift |= lift>=3
                for cap in (1,2,3,5):
                    capped = prod(r**valuation(successor,r) for r in primes
                                  if valuation(successor,r)<=cap*valuation(seed,r))
                    lifted = prod(r**valuation(successor,r) for r in primes
                                  if valuation(successor,r)-valuation(e,r)<=cap)
                    assert common**cap%capped==0
                    assert (common**cap*e)%lifted==0
                    checked += 1
    assert high_lift
    print('Checked shared-prime bounds',checked,'including a lift of at least three')


def known_cuts():
    count = 0
    for a,exponents in KNOWN:
        seed = 2**a+1
        for j in range(7):
            low = [p**e+1 for p,e in exponents.items() if e%(2**j)]
            demand = prod(p**e for p,e in exponents.items() if (p-1)%(2**(j+1)))
            assert (seed*prod(low))%demand==0
            count += 1
    print('Exact residue-class payments on known numbers',count)


def known_large_parts():
    count = 0
    for a, exponents in KNOWN:
        seed = 2**a+1
        outside = [p for p in exponents if seed%p]
        X = max([2,*outside])
        for z in sorted({X,X+1,2*X,4*X}):
            seed_budget = prod(p**e for p,e in exponents.items() if seed%p==0 and p>z)
            for threshold in (1,2,3,4,8):
                receipt = 1
                for p,e in exponents.items():
                    if e < threshold:
                        continue
                    remainder = p**e+1
                    for r in [2,*odd_primes(z)]:
                        while remainder%r==0:
                            remainder//=r
                    receipt *= remainder
                assert seed_budget%receipt==0
                count += 1
    print('Checked collective high-prime receipts',count)


if __name__=='__main__':
    if not __debug__:
        raise ValueError('Enable assertions.')
    check_orders()
    overlap_control()
    known_cuts()
    known_large_parts()
