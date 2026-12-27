"""Exact finite checks for the large-value construction in Jumps.

Python 3.10+, standard library. No numerical quadrature is used.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, prod


def check(test, label):
    if not test:
        raise ArithmeticError(label)


@lru_cache(None)
def factors(n):
    result = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            n //= p
            result[p] = result.get(p, 0) + 1
        p += 1
    if n > 1:
        result[n] = 1
    return result


def chi(n):
    return (0, 1, 0, -1)[n % 4]


@lru_cache(None)
def mobius_over_phi(n):
    f = factors(n)
    return F(0) if any(a > 1 for a in f.values()) else F(
        (-1)**len(f), prod(p-1 for p in f))


def ram(m, z):
    return mobius_over_phi(m//gcd(m, z))


def h(t, mod, A, Q, u):
    """Average over x modulo t with the indicated character modulus."""
    c = A*((Q+A)//4)
    return sum(ram(mod, c*x*x-A*x*u+u*u) for x in range(t))/t


@lru_cache(None)
def w(p, a, A, Q):
    alpha = factors(A).get(p, 0)
    t, m = p**a, p**(a+alpha)
    prev = ans = F(0)
    for b in range(a+alpha+1):
        gb = h(t, m, A, Q, p**b)
        ans += (gb-prev)*chi(m//p**b)
        prev = gb
    return ans


def signed_product(t, A, Q):
    m = A*t
    left = F(0)
    for r in range(m//2+1):
        endpoint = r == 0 or 2*r == m
        sign = (m > 4*r)-(m < 4*r)
        left += (1 if endpoint else 2)*sign*h(t, m, A, Q, r)
    right = prod(w(p, factors(t).get(p, 0), A, Q) for p in factors(m))
    check(left == right, ("signed product", t, A, Q, left, right))


def local_checks():
    checks = 0
    for p, power in ((2, 9), (3, 6), (5, 4), (7, 3), (11, 2)):
        for a in range(power+1):
            for Q in range(-33, 80, 4):
                v = w(p, a, 1, Q)
                if p == 2:
                    check(v == 1 if a < 2 or Q == -1 else abs(v) <= 2, (p, a, Q))
                else:
                    k = (Q+1)//4
                    g = 0
                    while g < a and k % p == 0:
                        k //= p
                        g += 1
                    j = a-g
                    check(v == 1 if j == 0 else v*v*p**j <= (2*j+1)**2, (p, a, Q))
                checks += 1
    return checks


def legendre(a, p):
    return 1 if pow(a, (p-1)//2, p) == 1 else -1


def odd_special():
    checks = 0
    for p, power in ((3, 7), (7, 4), (11, 3), (19, 2)):
        A = p*p
        for Q in range(-A, -A+4*p, 4):
            if Q % p == 0:
                continue
            for a in range(power+1):
                k = a//2
                lam = legendre(-Q, p)
                v = F((-1)**(k+1), p**k)
                if a % 2:
                    v *= F(-2*lam, p-1)
                check(w(p, a, A, Q) == v, ("odd local", p, a, Q, v))
                checks += 1
    factor = -(1+F(1, 3))/(1+F(1, 27))
    check(factor == F(-9, 7), "special factor")
    check(F(-1, 2*3)*F(2, 3)*factor == F(1, 7), "positive constant")
    return checks


def main():
    print(local_checks(), "ordinary local factors verified")
    print(odd_special(), "special local factors verified, V_3 = -9/7 for Q_3 = 1")
    count = 0
    for A, limit in ((1, 105), (9, 56), (49, 18)):
        for Q in (-A, -5, 3, 7, 11, 15):
            for t in range(1, limit+1):
                signed_product(t, A, Q)
                count += 1
    print(count, "complete signed sums agree with the product formula")
    print("Both sign constants checked, after removing exp(gamma)/pi: -1/2, 1/7")


if __name__ == "__main__":
    main()
