"""Exact lower bound on the necessary mass beyond the first four exact squares."""
from fractions import Fraction
from math import gcd, isqrt, prod

SINGLE = (3, 5, 7, 13)
CUT = 1000
END = 3_000_000
SCALE = 10**18
MASS = Fraction(9, 10_000_000)


def sieve(limit):
    flags = bytearray([1]) * (limit+1)
    flags[:2] = b'\0\0'
    for p in range(2, isqrt(limit)+1):
        if flags[p]:
            flags[p*p::p] = bytes((limit-p*p)//p+1)
    return flags


def rounded_up(n, d):
    return (n+d-1)//d


def local_bound(flags, squares, a, restricted=False):
    base = Fraction(128,65)*prod(Fraction(p*p+1, p*p) for p in squares)
    bucket = 0
    for p in range(3,CUT+1,2):
        if not flags[p] or p in SINGLE or p in squares:
            continue
        q = p**3
        if restricted and (gcd(q+1,1365) > 1 or base*(1+Fraction(1,q)) >= 2):
            q *= p
        bucket += rounded_up(SCALE,q)
    # One term at the left endpoint plus the integral in each coprime class mod 30.
    tail = 8 * (Fraction(1, CUT**3) + Fraction(1, 60*CUT**2))
    allowance = Fraction(bucket,SCALE) + tail
    return base*Fraction(2**a+1,2**a)/(1-allowance)


def run():
    flags = sieve(END)
    assert sum(gcd(i,30)==1 for i in range(30)) == 8
    assert sum(gcd(i,2310)==1 for i in range(2310)) == 480
    for squares, a, restricted in (
        ((17,19,23,29),12,False), ((11,19,23,29),12,False),
        ((11,17,29,31),12,False), ((11,17,19,37),16,False),
        ((11,17,19,31),20,True),
    ):
        high = local_bound(flags,squares,a,restricted)
        assert high < 2*(1-MASS)
        print(squares,a,'upper in trillionths',rounded_up(high.numerator*10**12,high.denominator))
    lo = 100_000
    summands = [rounded_up(SCALE,p*p) for p in range(lo+1,END+1,2) if flags[p]]
    tail = 480*(Fraction(1,END**2)+Fraction(1,2310*END))
    prime_tail = Fraction(sum(summands),SCALE)+tail
    assert prime_tail < MASS
    print('primes in finite tail',len(summands),
          'total upper in trillionths',rounded_up(prime_tail.numerator*10**12,prime_tail.denominator))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    run()
