"""Exact finite checks for Atoms in the nonnegative cyclotomic monoid.

Run with Python 3.10+ next to check_growth.py. These checks supplement
the proofs. In particular no sampling of angles is used in Lemma 3.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product as cartesian
from math import comb, gcd

from check_growth import dilate, multiply, phi, prime, product, require


def angular():
    # The keys denote powers of u=1/s and x in a/s^2 and b/s^4.
    a = {(0, 0): 1, (1, 1): 2, (2, 2): 4, (2, 0): -3}
    b = {(0, 0): 1, (1, 1): -2, (2, 2): 4, (2, 0): -5, (3, 1): 10,
         (3, 3): -8, (4, 4): 16, (4, 2): -20, (4, 0): 5}
    # Divide the difference by u^2(1-x) using 1-x^q.
    T = defaultdict(int)
    for (j, p), c in a.items():
        for (h, q), d in b.items():
            for i in range(p+q):
                T[j+h-2, i] += c*d
    # Substitute u=y/(2(1+y)) and multiply by 2(1+y)^4.
    rows = [[Q(0)]*6 for _ in range(5)]
    for (j, i), c in T.items():
        if c:
            require(0 <= j <= 4, "degree", j)
            for p in range(j, 5):
                rows[p][i] += Q(2*c*comb(4-j, p-j), 2**j)
    require(rows == [[8, 8, 0, 0, 0, 0], [30, 24, -8, 0, 0, 0],
                     [34, 16, -16, 8, 0, 0], [11, -2, -2, 16, 0, 0],
                     [1, 0, -2, 0, 8, 8]], "angular inequality", rows)

    # For the remaining rectangle use r0=(3-sqrt(5))/2 < 191/500.
    r = Q(191, 500)
    require(1-3*r+r*r < 0 and r**5 < Q(1, 120) and 3-10*r+7*r*r > 0,
            "radius")
    # (3-2t)^2 (320t^3-120t) differentiated, divided by (3-2t).
    e = (0, -120, 0, 320)
    deriv = multiply((3, -2), tuple(i*v for i, v in enumerate(e) if i))
    cubic = tuple(z-4*v for z, v in zip(deriv, e))
    require(cubic == (-360, 720, 2880, -3200), "cubic")
    for t in (Q(3, 4), Q(1)):
        require(sum(c*t**i for i, c in enumerate(cubic)) > 0
                and 2*cubic[2]+6*cubic[3]*t < 0, "concavity", t)
    u = Q(1, 120)
    value = 400*u/(1-u)**2 + 4*625*Q(9, 4)*u**2/(1-u)**4
    require(value == Q(760728000, 200533921) and value < 4, "bound")
    print("Five angular rows and convexity bound", value, "< 4")


def jordan(n, k):
    val = n**k
    for p in range(2, n+1):
        if n % p == 0 and prime(p):
            val = val // p**k * (p**k-1)
    return val


def center(f, k, sign):
    # Raw centered moment, allowing signed coefficients.
    a = [c*sign**i for i, c in enumerate(f)]
    return Q(sum((2*i-len(f)+1)**k*c for i, c in enumerate(a)), 2**k*sum(a))


def moments():
    for n in range(2, 151):
        f = phi(n)
        v = center(f, 2, 1)
        require(v == Q(jordan(n, 2), 12), "variance", n)
        require(center(f, 4, 1) == 3*v**2-Q(jordan(n, 4), 120), "fourth", n)
        if n > 2:
            index = 2*n if n % 2 else (n//2 if n % 4 else n)
            require(tuple(c*(-1)**i for i, c in enumerate(f)) == phi(index),
                    "minus sign", n)
            w = center(f, 2, -1)
            require(v/3 <= w <= 3*v, "comparison", n)
    require([(center(phi(n), 2, 1), center(phi(n), 2, -1))
             for n in (3, 10)] == [(Q(2, 3), 2), (6, 2)], "blocks")
    print("Both moments and the index comparison through 150")


def factorizations():
    for d in range(1, 80, 2):
        for p, n in ((3, 3), (5, 10)):
            h = d
            while h % p == 0:
                h //= p
            orders = [n*(d//h)*j for j in range(1, h+1) if h % j == 0]
            require(product(phi(i) for i in orders) == dilate(phi(n), d),
                    "odd dilation", n, d)
            for i in orders:
                a = phi(i)
                pair = (sum(a), sum(a[::2])-sum(a[1::2]))
                special = (3, 1) if p == 3 else (1, 5)
                require(pair == (special if i == orders[0] else (1, 1)),
                        "evaluations", i)
    for d in range(1, 81):
        orders = [i for i in range(12, 12*d+1, 12) if i//gcd(i, d) == 12]
        f = dilate(phi(12), d)
        require(product(phi(i) for i in orders) == f, "neutral factors", d)
        require(sum(f) == 1 and not any(f[1::2]), "neutral values", d)
        require(center(f, 2, 1) == center(f, 2, -1) == 8*d*d, "variance", d)
    print("80 odd-dilation and 80 neutral-dilation factorizations")


def mesh():
    cases = 0
    for d in range(8, 513):
        b = d//2
        powers = [1]
        while 4*powers[-1]**2 <= 2*b+1:
            powers.append(2*powers[-1])
        require(max(powers) <= b, "bound", d)
        # Every ordinary change uses a prefix of this same list.
        previous = None
        for amount in range(2*b+1):
            offsets = []
            for p in powers:
                digit = (amount//(p*p)) % 4
                offsets.extend([p]*digit+[0]*(3-digit))
            require(sum(t*t for t in offsets) == amount, "representation")
            value = 8*sum((d-t)**2+(d+t)**2 for t in offsets)
            if previous is not None:
                require(value-previous == 16, "reserved move", d, amount)
            else:
                initial = value
            if amount % 2 == 0 and amount < 2*b:
                t = amount//2
                old = value+8*((d-t)**2+(d+t)**2)
                new = initial+8*((d-t-1)**2+(d+t+1)**2)
                require(new-old == 16, "reset", d, t)
            previous = value
            cases += 1
    print("Reserve states checked:", cases, "with ordinary resets through d0=512")


@cache
def coefficients(l, h, k):
    if l:
        return multiply(coefficients(l-1, h, k), phi(2))
    if h:
        return multiply(coefficients(l, h-1, k), phi(3))
    if k:
        return multiply(coefficients(0, 0, k-1), phi(10))
    return (1,)


def examples():
    # (multiplicity at -1, powers of Phi_3 and Phi_10, degree, dip, values)
    data = [
        (0, 5, 3, 22, 11, (29, 3, 29)),
        (1, 6, 5, 33, 15, (125, 79, 88)),
        (2, 11, 10, 64, 32, (46665, 20860, 46665)),
        (3, 12, 12, 75, 36, (212835, 159233, 195315)),
        (4, 9, 11, 66, 33, (18736, 8768, 18736)),
        (5, 14, 16, 97, 47, (6652920, 5114204, 6083854)),
        (6, 15, 18, 108, 54, (40873512, 25000940, 40873512)),
        (7, 11, 16, 93, 44, (1004531, 668225, 963702)),
        (8, 16, 21, 124, 61, (413125723, 309978194, 429297652)),
    ]
    for l, h, k, d, j, triple in data:
        P = coefficients(l, h, k)
        require(len(P) == d+1 and min(P) > 0 and P[j-1:j+2] == triple, "signs", l)
        require(triple[0] > triple[1] < triple[2], "dip", l)
        count = 0
        for i, a, b in cartesian(range(l+1), range(h+1), range(k+1)):
            if (i, a, b) in ((0, 0, 0), (l, h, k)):
                continue
            X, Y = coefficients(i, a, b), coefficients(l-i, h-a, k-b)
            require(min(X) < 0 or min(Y) < 0, "nonnegative split", l, i, a, b)
            count += 1
        require(count == (l+1)*(h+1)*(k+1)-2, "divisors")
        print("Atom", (l, h, k), "degree", d, "dip at", j, triple,
              "proper nontrivial divisors tested", count)


if __name__ == "__main__":
    angular()
    moments()
    factorizations()
    mesh()
    examples()
