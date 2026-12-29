"""Exact membership and full ray classification in the four-index family.

    python four_factors.py test 7 4 1 1
    python four_factors.py ray 6 4 1 1

The ray algorithm terminates mathematically, with no practical bound on
its running time. Most small examples need only the elementary fast paths.
The only local dependency is check_growth.py.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import count, product

from check_growth import multiply, phi, require

FACTORS = tuple(phi(i) for i in (4, 9, 25, 30))
DEGREES = tuple(len(f)-1 for f in FACTORS)


def degree(x):
    return sum(n*e for n, e in zip(DEGREES, x))


def power(f, e):
    if e < 0:
        raise ValueError("negative exponent")
    out = (1,)
    while e:
        if e % 2:
            out = multiply(out, f)
        e //= 2
        if e:
            f = multiply(f, f)
    return out


def factors_product(factors):
    out = (1,)
    for f in factors:
        out = multiply(out, f)
    return out


def expand(x):
    return factors_product(power(f, e) for f, e in zip(FACTORS, x))


DEN = factors_product(FACTORS)
DER = tuple(multiply(tuple(i*c for i, c in enumerate(f)),
                     factors_product(FACTORS[:t]+FACTORS[t+1:]))
            for t, f in enumerate(FACTORS))


def coefficients(x):
    """Yield the coefficients through the midpoint in a 36-term recurrence."""
    if len(x) != 4 or min(x) < 0:
        raise ValueError("four nonnegative integers required")
    s = [sum(e*c for e, c in zip(x, col)) for col in zip(*DER)]
    step = len(DEN)-1
    require(step == 36 and DEN[0] == 1 and s[0] == 0, "recurrence")
    buf = [1]+[0]*(step-1)
    yield 1
    for j in range(1, degree(x)//2+1):
        num = sum((s[h]-(j-h)*DEN[h])*buf[(j-h) % step]
                  for h in range(1, min(step, j)+1))
        q, rem = divmod(num, j)
        require(not rem, "nonintegral coefficient", x, j)
        buf[j % step] = q
        yield q


def first_descent(x):
    """Return the first failing index and both coefficients, or None."""
    prev = 1
    for j, c in enumerate(coefficients(x)):
        if c < prev:
            return j, prev, c
        prev = c
    return None


def rational_gap(p, r, t):
    """P(r)^2 - |P(r z)|^2, z+z^(-1)=2t, via Horner in {1,z}."""
    a = u = v = 0
    for c in reversed(p):
        a = c+r*a
        u, v = c-r*v, r*(u+2*t*v)
    return a*a-(u*u+2*t*u*v+v*v)


def algebraic_gap_zero(p, h, r, t):
    """Test a polynomial identity in Q[X]/(h), with low coefficients first."""
    r, t = tuple(map(Q, r)), tuple(map(Q, t))
    m = len(h)-1
    require(m > 0 and h[m] != 0 and h[0]*sum(h) < 0, "root bracket")
    require(len(r) == len(t) == m, "algebraic inputs")

    def const(c):
        return (Q(c),)+(Q(0),)*(m-1)

    def add(a, b, q=1):
        return tuple(i+q*j for i, j in zip(a, b))

    def mul(a, b):
        z = list(multiply(a, b))
        for i in range(len(z)-1, m-1, -1):
            if z[i]:
                c = z[i]/h[m]
                for j in range(m+1):
                    z[i-m+j] -= c*h[j]
        return tuple(z[:m])

    # Sufficient bounds throughout [0,1] for 0<r<=1 and -1<=t<1.
    def bounds(v):
        return (v[0]+sum(min(0, y) for y in v[1:]),
                v[0]+sum(max(0, y) for y in v[1:]))

    lo, hi = bounds(r)
    if lo <= 0 or hi > 1:
        return False
    lo, hi = bounds(t)
    if lo < -1 or hi >= 1:
        return False
    a = u = v = const(0)
    for c in reversed(p):
        a = add(const(c), mul(r, a))
        u, v = add(const(c), mul(r, v), -1), mul(r, add(u, mul(t, v), 2))
    return mul(a, a) == add(add(mul(u, u), mul(v, v)), mul(t, mul(u, v)), 2)


def candidates():
    # Fair enumeration. Each height has only finitely many choices.
    for B in count(2):
        for m in range(2, B+1):
            numbers = range(-B, B+1)
            for h in product(numbers, repeat=m+1):
                if not h[m] or h[0]*sum(h) >= 0:
                    continue
                for den in range(1, B+1):
                    for a in product(numbers, repeat=2*m):
                        w = tuple(Q(y, den) for y in a)
                        yield h, w[:m], w[m:]


def ray(x):
    """Return the least member in each residue, or a failure certificate."""
    if len(x) != 4 or min(x) < 0 or not sum(x):
        raise ValueError("choose a nonzero nonnegative vector")
    if not x[3]:
        return None, "zero linear coefficient"
    algebraic = candidates()
    p = None
    for k in count(1):
        if first_descent(tuple(k*e for e in x)) is None:
            m = k
            break
        # Any strict violation has a rational witness. A lone irrational
        # equality is covered by one step of the separate enumeration.
        if p is None:
            p = expand(x)
        for i in range(k, 0, -1):
            r = Q(i, k)
            for j in range(-k, k):
                t = Q(j, k)
                if rational_gap(p, r, t) <= 0:
                    return None, ("rational", r, t)
        h, r, t = next(algebraic)
        if algebraic_gap_zero(p, h, r, t):
            return None, ("algebraic", h, r, t)
    # Positive power found. Every sufficiently large power now qualifies.
    least = [0]+[None]*(m-1)
    for k in count(m+1):
        if None not in least:
            break
        if least[k % m] is None and first_descent(tuple(k*e for e in x)) is None:
            least[k % m] = k
    return tuple(least), None


def generators(least):
    m = len(least)
    # Apart from m, only nonzero residue minima can be irreducible.
    values = [m]+list(least[1:])
    return tuple(sorted(v for v in values if not any(
        a < v and v-a >= least[(v-a) % m] for a in values)))


def main():
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("action", choices=("test", "ray"))
    arg.add_argument("x", nargs=4, type=int, metavar="exponent")
    opts = arg.parse_args()
    x = tuple(opts.x)
    if min(x) < 0 or (opts.action == "ray" and not sum(x)):
        arg.error("exponents must be nonnegative and the ray vector nonzero")
    if opts.action == "test":
        bad = first_descent(x)
        print("Degree", degree(x), "unimodal", bad is None)
        if bad:
            print("First descent j, p[j-1], p[j]:", *bad)
        return
    least, failure = ray(x)
    if failure is not None:
        print("No positive multiple qualifies.", failure)
    else:
        print("Least positive multiple:", len(least))
        print("Residue minima starting at 0:", *least)
        print("Minimal generators:", *generators(least))
        print("Conductor:", max(least)-len(least)+1)


if __name__ == "__main__":
    main()
