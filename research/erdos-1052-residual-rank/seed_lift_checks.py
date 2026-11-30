"""Exact arithmetic checks for the large-seed congruences and the Fermat cases."""
from math import gcd, prod
from five_even_case import certify_prime
from nine_seed_sieve import verify


P14 = (1784180997819127957596374417642156545110881094717 << 16)+1
P22 = (3853959202444067657533632211 << 24)+1


def replay():
    # Lucas's criterion with a supplied factorization of the 176-bit p-1.
    factors = [2]*16 + [3]*3 + [9959563,761145015334071629,8717008205877092841673]
    assert prod(factors)==P14-1
    for r in set(factors):
        certify_prime(r)
    assert any(pow(g,P14-1,P14)==1 and
               all(gcd(pow(g,(P14-1)//r,P14)-1,P14)==1 for r in set(factors))
               for g in range(2,200))
    certify_prime(P22)
    for k,p in ((14,P14),(22,P22)):
        assert pow(2,1 << k,p) == p-1
        assert pow(2,p-1,p*p) != 1
        assert pow(2,1 << k,p*p) != p*p-1
    assert P14%15 == 13 and P14 > 128 * 2**71
    assert P22%3 == 2 and P22 > 2 * 2**71
    # Each modulus-15 class of u yields the actual distinct collision pair.
    for t in range(1,241):
        x=256*t+1
        chain=[x]
        for j in range(1,8):
            y=chain[-1]+1
            chain.append(y//(y & -y))
            assert chain[-1]==2**(8-j)*t+1 and 128*chain[-1]>x
        for r in (3,5):
            if x%r!=1:
                assert sum(y%r==0 for y in chain)>=2
    print('Verified both certified Fermat divisors and the binary checkpoint identities.',flush=True)
    verify()


if __name__=='__main__':
    assert __debug__
    replay()
