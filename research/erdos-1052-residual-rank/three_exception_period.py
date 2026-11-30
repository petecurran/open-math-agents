"""Certify all inequalities for three exceptional odd primes at prime bases at least five."""

from fractions import Fraction as Q
from math import prod
from prime_power_period import PERIOD_CUTOFF, PRIME_CUTOFF, certify_small_factors, sieve


def f(q):
    return Q(q+1, q)


def r(a):
    return Q(2**(a+1), 2**a+1)


def main():
    primes = sieve(PRIME_CUTOFF)
    limits = {5: Q(1521005, 10**6), 11: Q(142, 100)}
    general = Q(139, 100)
    for b in (p for p in primes if 5 <= p < 128):
        d = 1
        while d*b < PERIOD_CUTOFF:
            d *= b
        assert d < PERIOD_CUTOFF <= d*b
        head = [q for q in primes[1:] if pow(2, 2*d, q) == 1]
        certify_small_factors(2**(2*d)-1, head)
        bound = prod(map(f, head)) / (1-Q(15,4096)-Q(2*d,17*PRIME_CUTOFF))
        assert bound < limits.get(b, general)
        if b == 5:
            assert 11 in head and 251 in head
        if b == 11:
            assert 23 in head
    # At 128 or above use step >= 2*128^(j+1) in the j-th positive layer.
    tail = Q(1,127)+Q(7*128,2*127**2)
    assert f(3)/(1-tail) < general

    u5 = limits[5]
    assert u5*f(9)/f(3)*f(5)*f(7)*f(11) < r(5)
    assert limits[11]*f(7)*f(11)*f(13) < r(5)

    # At base 5, 11 and 251 belong to the tower. Its abundance falls
    # whenever one of these bases is missing or has exponent >= 2.
    assert u5*f(121)/f(11)*f(7)*f(13)*f(17) < r(5)
    assert (11+1)%3 == 0 and (251+1)%9 == 0 and (17+1)%9 == 0
    assert u5*f(251**2)/f(251)*f(7)*f(13)*f(19) < r(6)

    improved5 = u5*f(121)/f(11)*f(251**2)/f(251)
    improved11 = limits[11]*f(23**2)/f(23)
    assert improved5 < Q(1401,1000) and improved11 < general
    assert general*f(5)*f(11)*f(13) < r(6)
    assert improved5*f(5)*f(13)*f(17) < r(6)
    assert Q(1401,1000)*f(5)*f(7)*f(52) < r(8)
    assert Q(1401,1000)*f(5)*f(7)*f(169) < r(6)
    assert all(pow(2,j,7) != 6 for j in range(3))
    assert 2**6+1 == 5*13 and 2**8+1 > 5*51
    assert f(3)*f(5)*f(7)*f(13) == r(6)
    assert 87360 == 2**6*3*5*7*13
    print("Verified every finite tower head for 5 <= b < 128, the infinite tail, "
          "and the three-exception classification inequalities.")


if __name__ == "__main__":
    main()
