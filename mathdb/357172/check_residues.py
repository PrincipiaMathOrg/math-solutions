"""Finite tests for Polynomial residues in moving polytopes.

Python 3.10+, standard library. All arithmetic comparisons are exact.
These tests illustrate the arguments and do not establish asymptotic bounds.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm
from random import Random


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def sharp_carry_and_panels():
    def hits(q, values):
        return sum(4*j <= q and 4*(j+y) >= 3*q for j, y in enumerate(values))

    q = 315
    panels = (hits(q, (j*j % q for j in range(q))),
              hits(q, ((2*j+105*j*j) % q for j in range(q))))
    check(panels == (27, 23), panels)
    print("Figure counts for q=315:", *panels)
    print("Area and two-line limit:", F(1, 16)+F(1, 32), F(2, 3)*(F(1, 4)-F(5, 36)))
    for m in range(3, 74, 2):
        q = m*m
        count = sum(m*j % q + q//2 >= q for j in range(q))
        check(F(q//2-count, q) == (F(1, m)-F(1, q))/2, ("linear", q))
    for p, d in ((5, 2), (13, 2), (7, 3), (13, 3), (17, 4), (11, 5), (13, 6)):
        q = p**d
        check((p-1) % (2*d) == 0, ("prime condition", p, d))
        count = sum(pow(j, d, q)+q//2 >= q for j in range(q))
        check(F(q//2-count, q) == (F(1, p)-F(1, q))/2, ("higher", p, d))
    print("Sharp carry examples for d=1..6 verified")

    for q in range(5, 500):
        w = [j+(-j) % q for j in range(q)]
        check(sum(z >= q for z in w) == q-1 and sum(z > q for z in w) == 0, "ties")
        check(sum(z >= q+(-1)**q for z in w) == (q-1 if q % 2 else 0), "moving")
    print("Moving and fixed boundary counts verified through q=499")


def sublevels():
    cases = 0
    rng = Random(357172)
    for p, k in ((2, 5), (3, 3), (5, 2), (7, 2), (11, 1)):
        modulus = p**k
        for degree in (1, 2, 3):
            for _ in range(16):
                a = [rng.randrange(modulus) for _ in range(degree+1)]
                a[rng.randrange(len(a))] = 1
                roots = [x for x in range(modulus)
                         if not sum(b*x**i for i, b in enumerate(a)) % modulus]
                small = p**((k+degree-1)//degree)
                check(len({x % small for x in roots}) <= degree, ("root classes", p, k, a))
                co = {(i, j): rng.randrange(modulus)
                      for i, j in product(range(degree+1), repeat=2)}
                co[degree, degree] = 1
                zeroes = sum(sum(v*x**i*y**j for (i, j), v in co.items()) % modulus == 0
                             for x, y in product(range(modulus), repeat=2))
                check(zeroes**degree*modulus <= (degree**2*(k+1)*modulus**2)**degree,
                      ("sublevels", p, k, co))
                cases += 1
    print(cases, "pairs of one- and two-variable sublevel tests verified")


def orders():
    rng = Random(357172)
    cases = 0
    for q in range(2, 28):
        for _ in range(5):
            coefficients = [(rng.randrange(q), rng.randrange(q)) for _ in range(3)]

            def order(x, y):
                return q//gcd(q, *(a*x+b*y for a, b in coefficients))
            rho = min(max(abs(i), abs(j)) for i in range(q+1)
                      for j in range(-q, q+1) if (i or j) and order(i, j) == 1)
            delta = 0
            v = None
            l = 1
            for i, j in product(range(-rho, rho+1), repeat=2):
                if i == j == 0:
                    continue
                m = order(i, j)
                if m > rho:
                    continue
                check(m*max(abs(i), abs(j)) >= rho, (q, i, j, m))
                l = lcm(l, m)
                if v is None:
                    v = (m*i, m*j)
                if not delta:
                    delta = abs(v[0]*m*j-v[1]*m*i)
            if v is not None:
                if not delta:
                    delta = abs(v[0] or v[1])
                check(delta % l == 0 and delta <= 2*rho**4, (q, rho, l, delta))
            cases += 1
    print(cases, "lattice and common-minor tests verified")


def witnesses():
    # One input, B=(b,c) primitive, two projected coefficients.
    count = 0
    for c in range(1, 10):
        for b in range(1, c+1):
            if gcd(b, c) != 1:
                continue
            for n in range(1, 10):
                for z, w in product(range(n), repeat=2):
                    if gcd(n, z, w) != 1:
                        continue
                    g = gcd(c, n)
                    finite = gcd(z, g) == 1 and w % g == 0
                    # Solvability of c*a = m*z-b and c*a' = m*w modulo m*n.
                    direct = any((m*z-b) % gcd(c, m*n) == 0 and m*w % gcd(c, m*n) == 0
                                 for m in range(1, 2*c+1))
                    check(finite == direct, ("graph witness", c, b, n, z, w))
                    count += 1
    check(all((t*t-t) % 2 == 0 for t in range(24)), "two presentations")
    print(count, "primitive graph presentations compared with direct congruences")

    # Two fixed input coordinates, C diagonal, B0 the identity matrix.
    for a, b in product(range(1, 7), repeat=2):
        D = lcm(a, b)
        for n in range(1, 7):
            for r, s in product(range(n), repeat=2):
                direct = any((m*r-1) % gcd(m*n, a) == 0 and (m*s-1) % gcd(m*n, b) == 0
                             for m in range(1, 2*D+1))
                finite = any(gcd(m, D) == 1 and (m*r-1) % gcd(n, a) == 0
                             and (m*s-1) % gcd(n, b) == 0 for m in range(1, D+1))
                check(direct == finite, ("simultaneous witness", a, b, n, r, s))
    print("Two-input simultaneous witness tests passed")


if __name__ == "__main__":
    sharp_carry_and_panels()
    sublevels()
    orders()
    witnesses()
