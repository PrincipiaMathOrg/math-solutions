"""Rational checks for the phase lemma and four-factor counterexample.

Run under Python 3.10 or later, without external packages.
The full inequalities over the angle variable are proved in Balanced.tex.
"""
from fractions import Fraction as F
from math import comb, factorial


def require(ok, tag):
    if not ok:
        raise ArithmeticError(tag)


def mul(z, w):
    x, y = z
    a, b = w
    return x*a-y*b, x*b+y*a


def power(z, n):
    r = (F(1), F(0))
    for _ in range(n):
        r = mul(r, z)
    return r


def scaled(t, z):
    return (t*z[0], t*z[1])


def plus(*zz):
    return (sum(x for x, _ in zz), sum(y for _, y in zz))


def phase(n, r, co, si):
    """Exact calculations with u=r*(co-i*si)."""
    u = (r*co, -r*si)
    h, y = 1-u[0], -u[1]
    H = h*h+y*y
    B = 2*y/H
    c = (2*h/H-1, -B)
    require(co*co+si*si == 1 and si > 0, "angle")
    require(H <= 2*(1-r)**2, "exterior")

    def a(m):
        expanded = plus((m, 0), scaled(-1, c), mul(plus((m, 0), c), power(u, m)))
        short = plus(*(scaled((j+1)*(m-1-j), power(u, j)) for j in range(m-1)))
        require(expanded == mul(power((h, y), 2), short), "generating function")
        return expanded

    x1, y1 = a(n)
    x2, y2 = a(n+1)
    direct = y1*x2-y2*x1
    cn, sn = power((co, si), n)
    p = 2+2*n*h-n*(n+1)*H/2
    q = 1+2*n*h+n*(n-1)*H/2
    k = n*((n+1)*h+4*y*y/H)
    long = B*(1+r**(2*n)*q-r**n*p*cn)-r**n*k*sn
    by_pairs = H**2*sum((l-j)*(j+1)*(l+1)*r**(j+l)*power((co, si), l-j)[1]
                        for l in range(1, n) for j in range(l))
    require(long == direct == by_pairs and direct > 0, ("D", n, r, co, si))


def exp_lower(x):
    return sum(F(x)**k/factorial(k) for k in range(19))


def long_arcs():
    root2 = F(99, 70)
    require(root2**2 > 2, "upper bound for sqrt(2)")
    # sinh(t) <= t/(1-t^2/6).  The two strict bounds on arsinh
    # follow by squaring and using sin(pi/8)^2=(2-sqrt(2))/4.
    for t, s2 in ((F(5, 16), (2-root2)/4), (F(5, 8), F(1, 2))):
        require((t/(1-t*t/6))**2 < s2, "inverse hyperbolic sine")
    require(1/(1-F(5, 8)**2/6)**2 < F(4, 3), "sinh estimate")
    for z in (F(5, 2), F(5)):
        p = max(2+2*root2*z, F(5, 4)*z**2)
        require(p < exp_lower(z), "cosine term")
    require(F(125, 4)+(5*root2/4*F(4, 3)*125+50)/4 < exp_lower(5),
            "small positive angle")
    r = F(27, 100)
    require((2-r)**2 < 3 and r*F(6, 5)**3 < 1, "geometric bound")
    for n, b in ((4, F(1, 2)), (5, F(1))):
        s = (1-r)*n
        value = r**n*(max(2+2*root2*s, F(5, 4)*s*s)
                      + b*(5*root2/(4*r)*s**3+2*s*s))
        require(value < F(7, 10), ("large angle", n))
    print("Long-arc constants verified")


def example():
    m = 256
    tau, dr = F(1, 3), F(1, 72)
    r = F(3, 4)
    root3_lower = F(1732, 1000)
    require(root3_lower**2 < 3, "lower bound for sqrt(3)")
    require(1-root3_lower/3+F(1, 9) < (r-dr)**2, "disk contained in |u|<3/4")
    require((tau+dr)**2 < 2*(1-r)**2, "disk maps to exterior")
    require((1+r)/(1-r) == 7, "c0 bound")
    require(4*tau**6/m**3 == F(1, 3**6*2**22), "coefficient ratio")
    for n, target, eps in ((m, m, F(1, 32)), (4*m-6, 4*m, F(1, 64))):
        require((target-n+7+(n+7)*r**n)/target < eps, "A_n approximation")
    upper = F(25, 24)**6/64+F(33, 32)**4-1
    lower = F(6, 24)-sum(F(comb(6, j), 24**j) for j in range(2, 7))
    require(upper < F(1, 6) < F(1, 5) < lower, "Rouche comparison")
    print("Four factors: exact disk and Rouche bounds verified", upper, lower)


if __name__ == "__main__":
    count = 0
    for n in range(2, 21):
        for co, si in ((F(0), F(1)), (F(3, 5), F(4, 5)), (-F(3, 5), F(4, 5))):
            for r in (F(1, 10), F(1, 5), F(1, 3)):
                if r+1/r >= 4-2*co:
                    phase(n, r, co, si)
                    count += 1
    require(count == 133, "number of checks")
    print("Phase identities at", count, "rational test points")
    long_arcs()
    example()
