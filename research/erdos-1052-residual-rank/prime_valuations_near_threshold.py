"""Check the truncated binary weight inequality at fixed recipient primes."""
from fractions import Fraction
from itertools import combinations
from math import gcd, prod
from outside_prime_growth import KNOWN
from semismooth_successors import odd_primes, v2


def avoided(p, recipients, h=1):
    return all(pow(p,h,q) != q-1 for q in recipients)


def finite_majorant(outside, exponents, recipients, cap):
    limit = max(outside,default=1)
    primes = odd_primes(limit)
    uncharged = sum(v2(p+1)-1 for p in primes if avoided(p,recipients))
    charged_tail = sum(max(0,v2(p+1)-1-cap) for p in primes if not avoided(p,recipients))
    capacity = sum(exponents.get(q,0) for q in recipients)
    return len(primes) + uncharged + charged_tail + cap*capacity


def density_checks():
    checks = 0
    for size in range(1,4):
        for recipients in combinations((3,5,7,13),size):
            m = prod(recipients)
            units = [r for r in range(m) if gcd(r,m)==1]
            for h in (1,2,4,8):
                density = prod(1-Fraction(h if (q-1)%(2*h)==0 else 0,q-1) for q in recipients)
                assert density == Fraction(sum(avoided(r,recipients,h) for r in units),len(units))
                checks += 1
    return checks


def main():
    checked = 0
    for a,exponents in KNOWN:
        outside = [p for p in exponents if pow(2,a,p)!=p-1]
        weight = sum(v2(p**exponents[p]+1) for p in outside)
        for recipients in ((),(3,),(5,),(3,5),(3,5,7),(5,7,11,13)):
            for cap in range(8):
                assert weight <= finite_majorant(outside,exponents,recipients,cap)
                checked += 1
    d = Fraction(1,2)
    c = Fraction(3,5)
    threshold = (1-c*(1+d+(1-d)/2**3))/3
    assert threshold == Fraction(1,48)
    print('Finite weighted inequalities',checked,'CRT density checks',density_checks(),
          'ternary lower coefficient',threshold)


if __name__ == '__main__':
    if not __debug__:
        raise ValueError('Enable assertions.')
    main()
