"""Check the finite arithmetic for even a and orders dividing 2a."""
from fractions import Fraction
from math import isqrt, prod


def prime(p):
    return p >= 2 and all(p % j for j in range(2, isqrt(p)+1))


def v2(n):
    return (n & -n).bit_length()-1


small = [p for p in range(3,64,2) if prime(p)]
penalty = {p: 6-(p.bit_length()-1) for p in small}
assert sum(penalty.values()) == 36
assert all(p*(1 << penalty[p]) >= 64 for p in small)


def correction(z):
    return sum(penalty[p] for p in small if pow(2,z,p) == p-1)


candidates = [u for u in range(1,52) if 2*u+6 <= correction(2*u)+2*correction(u)]
assert candidates == [1,2,3,5]
print("remaining half-exponents",candidates)
for u,divisors in [(1,(3,5)),(2,(3,5,17)),(3,(3,3,5,7,13)),(5,(3,5,5,11,31,41))]:
    a=2*u
    assert prod(divisors) == 2**(2*a)-1 and all(map(prime,divisors))
    S=set(divisors)
    max_binary=sum(v2(p+1) for p in S)
    max_abundance=prod(Fraction(p+1,p) for p in S)
    required=Fraction(2**(a+1),2**a+1)
    if u==2:
        assert max_binary < a+1
    elif u==5:
        assert max_abundance < required
    else:
        assert max_abundance == required
        n=2**a*prod(S)
        assert n == {1:60,3:87360}[u]
        assert prod(1+x for x in [2**a,*S]) == 2*n
    print("a",a,"bases",sorted(S),"binary upper",max_binary,"abundancy upper",max_abundance,"target",required)
