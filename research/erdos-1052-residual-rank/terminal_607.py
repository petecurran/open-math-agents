"""Test the whole terminal-607 profile under the small missing-mass hypothesis."""
from argparse import ArgumentParser
from fractions import Fraction
from functools import cache
from math import gcd, isqrt
from pathlib import Path

import small_child_reduction as graph
from missing_birth_candidates import birth_limit, candidate_registers, prime_power_table
from missing_birth_deeper import small_exponents_close
from missing_three_graph import possible_prime


PREFIX = (3, 5, 19, 607)
PAID = 2 + 1 + 2 + 5
SCHEDULE = ((41,30), (52,39), (65,50), (79,62), (96,77), (108,90))


def candidates():
    limit = birth_limit(20)
    count, choices = candidate_registers(PREFIX, prime_power_table(limit))
    assert (limit, count, len(choices), max(choices)) == (1398108, 37945, 35274, 699019)
    # Independent enumeration from prime bases, with trial sieving of primes
    # in short segments and direct multiplication to visit their powers.
    primes = [p for p in range(2, isqrt(limit)+1)
              if all(p % i for i in range(2,isqrt(p)+1))]
    independent = set()
    records = 0
    for lo in range(2, limit+1, 8192):
        hi = min(lo+8192, limit+1)
        flags = bytearray([1])*(hi-lo)
        for p in primes:
            start = max(p*p, ((lo+p-1)//p)*p)
            if start<hi:
                flags[start-lo::p] = bytes((hi-1-start)//p+1)
        for p in range(lo,hi):
            if flags[p-lo]:
                q = p
                while q<=limit:
                    if q%6==1 and q not in PREFIX:
                        d=q+1
                        while d%2==0:
                            d//=2
                        if d>=5 and d!=607 and gcd(d,285)==1:
                            independent.add(d)
                            records+=1
                    q*=p
    assert independent==choices and records==count
    return sorted(choices)


def verify(binary):
    graph.ln2 = cache(graph.ln2)
    opts = dict(terminal=True, second=19, after_second=607)
    assert graph.classify(binary, 0, 5, 35, 20, **opts)
    pending = candidates()
    closed_at = {}
    for height, k in SCHEDULE:
        remaining = []
        for i, d in enumerate(pending):
            if (not small_exponents_close(d, PREFIX, PAID, k)
                    or not graph.classify(binary, d, 5, height, k, **opts)):
                remaining.append(d)
            else:
                closed_at[d]=k
            if i % 256 == 255:
                for fn in (graph.log_interval, graph.relaxed_base, possible_prime):
                    fn.cache_clear()
            if (i+1)%5000==0:
                print(f'height={height}, tested={i+1}/{len(pending)}', flush=True)
        print(f'height={height}, k={k}, tested={len(pending)}, remaining={len(remaining)}',
              remaining[:15], flush=True)
        pending=remaining
        if not pending:
            break
    assert not pending, pending
    # After cutting a suffix starting at w>=2^(k+1)-1, the same finite
    # birth index remains valid at a>=k, with the extra reciprocal allowance.
    cut = Fraction(1, 2**207) + Fraction(1, 2**(k+1))
    assert cut<=Fraction(1,2**k)
    # At large a the ordinary-only graph excludes effective sum <=2^-20.
    assert Fraction(1,2**20) - cut > Fraction(1,2**20+5)
    shifts=[j for j in range(1,k+2,2) if j+PAID<=k or 607*2**j<2**(k+1)]
    print('Largest closing k:',k,'Possible next shifts:',
          [j for j in shifts if graph.relaxed_base(607*2**j-1)],flush=True)
    return closed_at


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('binary',type=Path)
    assert __debug__
    verify(parser.parse_args().binary.resolve())
