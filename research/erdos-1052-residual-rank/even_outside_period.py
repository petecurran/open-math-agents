"""Verify the global even-period classification, using exact integer arithmetic."""
from fractions import Fraction
from math import isqrt, prod


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))


def factors(n):
    result = []
    p = 2
    while p*p <= n:
        while n % p == 0:
            result.append(p)
            n //= p
        p = 3 if p == 2 else p+2
    if n > 1:
        result.append(n)
    assert all(map(prime, result))
    return result


def verify():
    small = [p for p in range(3, 256, 2) if prime(p)]
    cost = {p: 8-(p.bit_length()-1) for p in small}
    assert all(p*(1 << cost[p]) >= 256 for p in small)
    assert sum(cost.values()) == 119
    cutoff = 4*119-8
    correction = [sum(cost[p] for p in small if pow(2, z, p) == p-1)
                  for z in range(cutoff+1)]
    assert max(correction[1:]) == 25
    weights = [(1+z%2)*((z+c)//8) for z,c in enumerate(correction)]
    pairs = [(a, u) for a in range(1,cutoff+1) for u in range(1, a//2+1)
             if a+1 <= weights[a]+weights[u]+u]
    assert pairs == [(2,1),(3,1),(5,1),(5,2),(6,3),(7,3),(10,5),(11,5),(15,7)]
    print("Initial exponent bound", cutoff)
    print("Maximum small-prime correction", max(correction[1:]))
    print("Candidate pairs (binary exponent, half-period)", pairs)
    solutions = []
    for a,u in pairs:
        seed, shifted = 2**a+1, 2**(2*u)-1
        left, right = factors(seed), factors(shifted)
        assert prod(left) == seed and prod(right) == shifted
        pool = sorted(set(left+right))
        maximum = prod(Fraction(p+1,p) for p in pool)
        required = Fraction(2**(a+1),seed)
        assert maximum <= required
        if maximum == required:
            n = (1 << a)*prod(pool)
            assert prod([1+2**a, *(p+1 for p in pool)]) == 2*n
            solutions.append((n,a,2*u))
        print(a,2*u,pool,maximum,required)
    assert solutions == [(60,2,2),(87360,6,6)]
    print("All solutions (n, binary exponent, even period)", solutions)


if __name__ == "__main__":
    verify()
