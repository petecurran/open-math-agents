"""Query an exact primorial gcd and count distinct unnamed large prime divisors."""
from functools import lru_cache
from subprocess import PIPE, Popen

from fixed_binary_ordered import full_factors


class DebtSieve:
    def __init__(self, executable, limit):
        self.limit = limit
        self.process = Popen([str(executable), str(limit)], stdin=PIPE, stdout=PIPE, text=True)

    @lru_cache(32768)
    def split(self, n):
        print(n, file=self.process.stdin, flush=True)
        radical, remainder, count = map(int, self.process.stdout.readline().split())
        head = full_factors(radical) if radical > 1 else ()
        assert all(e == 1 and p <= self.limit for p,e in head)
        value = n
        for p,_ in head:
            while value % p == 0:
                value //= p
        assert value == remainder
        return frozenset(p for p,_ in head), count

    def close(self):
        self.process.stdin.close()
        assert self.process.wait() == 0


def coprime_parts(unpaid, fixed):
    """Distinct pairwise-coprime divisors of unpaid from the fixed successors."""
    from math import gcd
    parts = {g for x in fixed.values() if (g := gcd(unpaid,x+1)) > 1}
    while True:
        ordered = sorted(parts)
        for i,b in enumerate(ordered):
            for a in ordered[:i]:
                g = gcd(a,b)
                if g > 1:
                    parts.difference_update((a,b))
                    parts.update(t for t in (g,a//g,b//g) if t>1)
                    break
            else:
                continue
            break
        else:
            return sorted(parts)


def pure_or_neighbor(residual, small_limit, upper):
    """List small roots when two unknown primes must carry a large residual."""
    # The caller has already stripped every prime through small_limit.
    assert upper+1 < (small_limit+1)**2
    pure = set()
    paired = set()
    max_j = (residual.bit_length()-1) // (small_limit.bit_length()-1) + 1

    def root(j, h):
        # Solve residual = r^j for h=0, or (h*r-1)*r^j otherwise.
        lo, hi = small_limit+1, upper+1
        while lo <= hi:
            mid = (lo+hi)//2
            value = mid**j
            if h:
                value *= h*mid-1
            if value == residual:
                return mid
            if value < residual:
                lo = mid+1
            else:
                hi = mid-1
        return None

    def prime(n):
        return full_factors(n) == ((n,1),)

    for j in range(1,max_j+1):
        # A loose bit interval makes the exact root searches rare.
        if (small_limit+1)**j <= residual <= (upper+1)**j:
            r = root(j,0)
            if r is not None and prime(r):
                pure.add(r)
        low_pow = (small_limit+1)**j
        high_pow = (upper+1)**j
        first = max(2,(residual//high_pow+1)//(upper+1))
        last = min((upper+1)//(small_limit+1), (residual//low_pow+1)//(small_limit+1))
        for h in range(first + first%2,last+1,2):
            r = root(j,h)
            if r is not None:
                x = h*r-1
                if x <= upper and prime(x) and prime(r):
                    paired.add((x,r))
    return pure,paired


@lru_cache(4096)
def progression_divisor(value, modulus, lower, upper):
    """Return a prime, zero for an exhausted progression, or None for an open interval."""
    upper = min(upper, value)
    if value <= upper:
        return full_factors(value)[0][0]
    start = ((lower+modulus-1)//modulus)*modulus+1
    if (upper-start)//modulus + 1 > 2500000:
        return None
    for candidate in range(start,upper+1,modulus):
        if value % candidate == 0:
            # Every possible smaller prime divisor was previously excluded,
            # either by the primorial or by this same progression.
            return full_factors(candidate)[0][0]
    return 0
