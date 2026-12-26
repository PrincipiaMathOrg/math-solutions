"""Rational checks of the scalar inequalities in Sections.tex.

Use Python 3.10+ without -O. This file uses no special-function packages.
The logarithm and exponential enclosures include explicit tail bounds.
"""
from fractions import Fraction as F
from math import factorial, prod


def log_bounds(x, n=64):
    """Enclose log(x) for rational x >= 1 by the atanh series."""
    assert x >= 1
    t = (x-1)/(x+1)
    low = 2*sum(t**(2*k+1)/(2*k+1) for k in range(n))
    high = low + 2*t**(2*n+1)/((2*n+1)*(1-t*t))
    return low, high


def alpha_sign(x):
    # Sign of log(x) + x log(2).
    lo, hi = log_bounds(1/x)
    lo2, hi2 = log_bounds(F(2))
    if x*lo2 > hi:
        return 1
    assert x*hi2 < lo
    return -1


def profile_sign(x, n=34):
    assert 0 < x < 1
    f = 1 - sum(x**k/((2*k-1)*factorial(k)) for k in range(1, n+1))
    if f < 0:
        return -1
    assert f > F(2, factorial(n+1))
    return 1


def check():
    a = F(34, 53)
    assert a**53*2**34 > 1
    assert alpha_sign(F(16, 25)) < 0 < alpha_sign(F(13, 20))
    for name, test, x in (
        ('critical power', alpha_sign, 64118574450498598448),
        ('profile root', profile_sign, 85403265659819698978)
    ):
        lo, hi = F(x, 10**20), F(x+1, 10**20)
        assert test(lo) * test(hi) == -1
        print(name, 'between', '0.'+str(x), 'and', '0.'+str(x+1))

    n = 160
    r = factorial(n)/prod(k+a for k in range(n))
    assert r**53 > F(7, 5)**53 * (n+a)**19
    assert sum(F(1, factorial(k)) for k in range(6)) > F(27, 10)
    assert (10*a/27)**34 < F(2, 5)**53
    d = F(2, 7)
    assert log_bounds(F(2))[1] < F(7, 10)
    assert log_bounds(F(3, 2))[1] < F(41, 100)
    assert log_bounds(F(3))[1] < F(11, 10)
    assert d*a*F(7, 10) < (1-a)**2
    assert d*(2*a*F(41,100)/((1-a)*(2-a))+a*F(11,10)/(2-a)) < 1-2*a/3
    assert d*(sum(a/(k*(k-a)) for k in range(1,5))+a/4) < 1-a/2
    print('Gamma, variation bound and the three mass budgets passed.')

    assert F(5,7)**53 < F(19,34)**53 * 2**19
    assert F(5,7)**53 * F(8,5)**34 < 1
    assert F(5,7)**53 < F(2,3)**53 * F(7,5)**19
    x = F(11,56)*F(314,100)
    assert x-x**3/6 > F(4,7)
    p = F(11,32)
    for t in (F(7,5), F(2)):
        gap = F(4,5)-p*t
        assert 0 < gap < F(1,2) and t*gap >= F(9,40)
    assert 16*p*F(9,40) - 2*F(19,53)*F(5,3) > 0
    assert (F(1,4)+F(3,7))/F(3,4) < F(11,12)
    assert F(4,5)**4 > F(1,3) and 15**2 >= 10**2 * 2
    assert 7*(F(32,31)-1) < F(1,4)  # exp(1/32) < 32/31
    assert (600-2)**2 > (6+384)**2 * 2
    assert F(600,5_000_000) < F(1,3600)
    print('Angle, first-block and annulus comparisons passed.')


if __name__ == '__main__':
    check()
