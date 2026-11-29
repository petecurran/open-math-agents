"""Replay integer factorizations using trial division and Lucas primality tests."""
from functools import cache
from math import gcd, prod
from pathlib import Path
import json

TRIAL = 5_000_000
HINTS = json.loads(Path(__file__).with_name('rank-factors.json').read_text())


@cache
def factor(n):
    if n<1:
        raise ValueError('positive factorization required')
    if n<=TRIAL:
        result=[]
        d=2
        while d*d<=n:
            while n%d==0:
                result.append(d)
                n//=d
            d=3 if d==2 else d+2
        if n>1:
            result.append(n)
        return tuple(result)
    result=tuple(HINTS[str(n)])
    assert result==tuple(sorted(result)) and prod(result)==n
    assert all(proven_prime(p) for p in set(result))
    return result


@cache
def proven_prime(p):
    if p<=TRIAL:
        return p>=2 and factor(p)==(p,)
    # Every prime divisor of p must be 1 mod p-1, by the full Lucas criterion.
    # Each witness enforces the complete q-part of p-1 in that divisor's group order.
    for q in set(factor(p-1)):
        for a in range(2,1001):
            if pow(a,p-1,p)==1 and gcd(pow(a,(p-1)//q,p)-1,p)==1:
                break
        else:
            return False
    return True
