"""Check the small-base inequalities forcing the simple core 3, 5, 7."""
from math import prod
from fractions import Fraction as Q
from prime_power_period import TWO_BOUND, THREE_BOUND

def f(x):
    return Q(x+1, x)

def r(a):
    return Q(2**(a+1), 2**a+1)

def main():
    for u,exceptional in [(TWO_BOUND,(7,11,13)),(THREE_BOUND,(5,11,13))]:
        assert u*f(9)/f(3)*prod(map(f,exceptional)) < r(5)
    assert (17+1)%9 == 0 and pow(2,8,17) == 1
    assert TWO_BOUND*f(17**2)/f(17)*f(25)/f(5)*f(7)*f(11)*f(13) < r(5)
    assert (19+1)%5 == 0 and pow(2,18,19) == 1
    assert THREE_BOUND*f(19**2)/f(19)*f(11)*f(13)*f(23) < r(5)
    assert THREE_BOUND*f(25)*f(13)*f(23) < r(5)
    assert THREE_BOUND*f(25)*f(11)*f(23) < r(6)
    assert THREE_BOUND*f(625)*f(11)*f(13) < r(6)
    assert 2**6+1 == 5*13 and 25+1 == 2*13
    assert pow(2,5,11)==10 and pow(2,10,11)==1
    assert all(pow(2,e,11)!=10 for e in range(0,10,2))
    assert 2**8+1 == 257 and 325%257
    u2=TWO_BOUND*prod(f(q*q)/f(q) for q in (17,257,641,65537))
    assert u2*f(13)*f(19)*f(31) < r(6)
    assert THREE_BOUND*f(49)/f(7)*f(5)*f(13)*f(31) < r(6)
    assert (r(8)/(f(3)*f(5)*f(7)))==Q(280,257)
    assert f(257**2)*f(13) < Q(280,257)
    assert f(257**2)*f(25)**2 < Q(280,257)
    assert f(13)*f(85) > Q(280,257) > f(13)*f(86)*f(257**2)
    assert 2**10+1 == 25*41
    print("Small-base inequalities, the exponent-eight integer gap and the exponent-ten exclusion passed.")

if __name__=='__main__':
    main()
