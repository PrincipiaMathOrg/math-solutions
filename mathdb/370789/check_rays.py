"""Integer and rational checks for square dilations of class-number sums.

Python 3.10+, standard library. Use --figure to emit the cover plot.
No files read or written. In plots only, normalized coordinates use floats.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import gcd, isqrt, pi, prod


def require(condition, data):
    if not condition:
        raise ArithmeticError(data)


@cache
def factors(n):
    if n < 1:
        raise ValueError(n)
    result = []
    p = 2
    while p*p <= n:
        e = 0
        while n % p == 0:
            e += 1
            n //= p
        if e:
            result.append((p, e))
        p = 3 if p == 2 else p+2
    if n > 1:
        result.append((n, 1))
    return tuple(result)


def divisors(n):
    r = [1]
    for p, e in factors(n):
        r = [d*p**k for d in r for k in range(e+1)]
    return r


def squarepart(n):
    return prod(p**(a//2) for p, a in factors(n))


def kernel(n):
    return prod(p for p, a in factors(n) if a % 2)


def radical(n):
    return prod(p for p, _ in factors(n))


def unit_symbol(x, p):
    """Kronecker symbol at a prime."""
    if x % p == 0:
        return 0
    if p == 2:
        return 1 if x % 8 in (1, 7) else -1
    return 1 if pow(x, (p-1)//2, p) == 1 else -1


def symbol(x, n):
    return prod(unit_symbol(x, p)**a for p, a in factors(n))


def eligible(c, sign=1):
    return sign*c % 4 in (0, 3)


@cache
def forms(c):
    """Primitive positive definite reduced forms, discriminant -c."""
    require(eligible(c), ("discriminant", c))
    count = 0
    for a in range(1, isqrt(c//3)+1):
        for b in range(c % 2, a+1, 2):
            z, r = divmod(b*b+c, 4*a)
            if r == 0 and z >= a and gcd(a, b, z) == 1:
                count += 1 if b == 0 or b == a or a == z else 2
    return F(count, {3: 3, 4: 2}.get(c, 1))


def fundamental(b):
    return b if b % 4 == 3 else 4*b


def primitive_term(c):
    """A single order via its fundamental discriminant."""
    d = fundamental(kernel(c))
    f = isqrt(c//d)
    require(c == d*f*f, ("order", c, d, f))
    return forms(d)*f*prod(1-F(unit_symbol(-d, p), p) for p, _ in factors(f))


def geom(p, e):
    return (p**e-1)//(p-1)


@cache
def H(n):
    """Collect all orders with a common field by the conductor formula."""
    primes = [p for p, _ in factors(n)]
    bases = [1]
    for p in primes:
        bases += [p*b for b in bases]
    total = F(0)
    for b in bases:
        d = fundamental(b)
        if n % d:
            continue
        term = forms(d)
        for p, e in factors(n//d):
            j = e//2
            term *= geom(p, j+1)-unit_symbol(-d, p)*geom(p, j)
        total += term
    return total


def direct(n):
    """Independent checks by actual floors, residues and reduced forms."""
    s = n % 4
    sq = squarepart(n)
    f = sum(isqrt(j*n) for j in range(1, n//4+1))-F(n*n-1, 12)
    err = f-F((1-s)*n, 8)
    rem = F(sum(k*k % n for k in range(n)), n)
    hits = sum(k*k % n == 0 for k in range(1, 2*(n//4)+1))
    h = H(n)
    require(h == sum(forms(c) for c in divisors(n) if eligible(c)), ("forms", n))
    require(h == F(n-sq, 2)-rem, ("residue", n))
    require(4*err == sq-2*h-int(s in (1, 2)), ("quarter", n))
    require(hits == sq//2, ("hits", n))
    require(-2*(rem-F(n, 2)) >= 2*hits, ("raw", n))


def prime_grid(limit=150):
    checks = extra = 0
    for n in range(1, limit+1):
        for p in (2, 3, 5, 7, 11, 13):
            remainder = H(n*p**4)+p*H(n)-(p+1)*H(n*p*p)
            exceptional = p == 2 and n % 2 == 1
            expected = sum(primitive_term(8*d) for d in divisors(n)) if exceptional else 0
            require(remainder == expected, ("exception", n, p, remainder, expected))
            extra += exceptional
            checks += 1
    print("EXACT recurrences", checks, "exceptional", extra)


def z(a, t):
    """Z(a*t^2) divided by pi/sqrt(a)."""
    return H(a*t*t)/t


def smooth_grid():
    """Recover and re-evaluate the three 2-adic and two odd-prime directions."""
    def u(p, j):
        return sum((F(1, p**k) for k in range(j)), F(0))
    pairs = [(1, 3, 5), (3, 5, 7), (5, 3, 7), (7, 3, 5), (9, 5, 7)]
    total = rays = 0
    for a, p, r in pairs:
        for q in (1, 11, 13, 17, 19, 23, 11*13, 11**2):
            require(gcd(q, 2*a*p*r) == 1, ("coprime", a, p, r, q))
            def value(i, j, k):
                t = 2**i*p**j*r**k
                return z(a, t*q)-z(a, t)
            c = {}
            for j, k in product(range(2), repeat=2):
                def diff(i):
                    return sum((-1)**(j+k-b-e)*value(i, b, e)
                               for b in range(j+1) for e in range(k+1))
                x, y, w = (diff(i) for i in range(3))
                c[0, j, k], c[1, j, k] = x, y-x
                c[2, j, k] = w-F(3, 2)*y+x/2
            require(min(c.values()) >= 0, ("coefficient", a, p, r, q, c))
            rays += len(c)
            for i, j, k in product(range(5), range(4), range(4)):
                f = (F(1), u(2, i), u(2, max(0, i-1)))
                predicted = sum(entry*f[s]*u(p, j)**b*u(r, k)**e
                                for (s, b, e), entry in c.items())
                require(value(i, j, k) == predicted, ("grid", a, p, r, q, i, j, k))
                total += 1
    print("EXACT interpolation", total, "nonnegative coefficients", rays)



def odd_points(limit=2001):
    """Three consecutive square dilations; all comparisons are rational."""
    points = []
    for q in range(1, limit+1, 2):
        x = z(1, q)
        y = z(1, 2*q)-F(1, 4)
        w = z(1, 4*q)-F(5, 8)
        require(x >= 0 and y >= x and 2*w+x >= 3*y, ("three terms", q))
        points.append((q, x, y, w))
    return points


def chart():
    rows = odd_points()
    require(all(x*pi < 4 and y*pi < 8 for _, x, y, _ in rows), "out of plot")
    print(r"\foreach \xx/\yy in {")
    coords = [f"{pi*x:.5f}/{pi*y:.5f}" for q, x, y, _ in rows]
    for i in range(0, len(rows), 5):
        print(",".join(coords[i:i+5])+("," if i+5 < len(rows) else ""))
    print(r"}{\fill[navy,opacity=.62] (\xx,\yy) circle (1.05pt);}")


def checks():
    for n in range(1, 2001):
        direct(n)
    print("EXACT direct comparisons", 2000)
    count = equality = 0
    for a, t in product(range(1, 129), range(1, 33)):
        old, new = H(a), z(a, t)
        require(new >= old and ((new == old) == (t == 1 or new == 0)),
                ("monotonicity", a, t, old, new))
        count += 1
        equality += int(old == new)
    print("EXACT monotonicity", count, "equalities", equality)
    prime_grid()
    smooth_grid()
    rows = odd_points()
    print("EXACT odd triples", len(rows), "zero first", sum(x == 0 for _, x, _, _ in rows))
    for q in (1, 3, 5, 7, 11, 105, 1155):
        _, x, y, w = rows[q//2]
        print("q", q, "shifted values over pi", x, y, w,
              "coefficients over pi", x, y-x, w-F(3, 2)*y+x/2)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--figure", action="store_true", help="emit TikZ for page 1")
    args = parser.parse_args()
    chart() if args.figure else checks()
