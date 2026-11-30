"""Test any odd 3-exponent coprime to 15 against the 60-bit necessary congruence."""
from argparse import ArgumentParser
from math import gcd, prod


PRIMES = (5,7,11,13,17,31,41,61,73,97)
PERIOD = 15*2**60
MODULUS = 2**62 * 3 * prod(p*p if p in (5,11) else p for p in PRIMES)


def obstruction(b):
    if b<1 or gcd(b,30)!=1:
        raise ValueError('the class test requires a positive exponent coprime to 30')
    r=b%PERIOD
    value=pow(3,r,MODULUS)-1
    seen={}
    for i in range(2,62):
        q=(value>>i)+1
        if q%2==0:
            continue
        if q%3==0:
            return (i,'second multiple of 3')
        divisors=[p for p in PRIMES if q%p==0]
        if len(divisors)>1:
            return (i,'distinct prime divisors',divisors)
        for p in divisors:
            if p in seen:
                return (i,'repeats prime from earlier checkpoint',p,seen[p])
            if p in (5,11) and q%(p*p):
                return (i,'proper prime divisor of valuation one',p)
            seen[p]=i
    return None


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('exponent',type=int)
    b=parser.parse_args().exponent
    print(obstruction(b) or 'class survives these 60-bit tests')
