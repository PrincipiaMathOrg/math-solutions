"""Rational examples for unequal numerator/pole degrees in Exact.tex.

Run: python check_rectangular.py
Standard library only. Finite examples and exact leading-limit algebra do not
prove the general fixed-radius termination argument.
"""

from fractions import Fraction as F
from math import comb, factorial

if not __debug__:
    raise RuntimeError("Run without -O: checks use assert statements")


def trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def add(a, b):
    return trim([(a[i] if i < len(a) else 0) +
                 (b[i] if i < len(b) else 0)
                 for i in range(max(len(a), len(b)))])


def mul(a, b):
    out = [F(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return trim(out)


def scale(a, c):
    return trim([c*x for x in a])


def shift(a, n):
    return [F(0)]*n+list(a)


def value(a, x):
    y = F(0)
    for c in reversed(a):
        y = y*x+c
    return y


def omega_poly(u):
    a = [F(1)]
    for k in range(1, u+1):
        a = mul(a, [F(k), F(1)])
    return scale(a, F(1, factorial(u)))


def lagrange(nodes, i):
    out = [F(1)]
    den = F(1)
    for j in nodes:
        if i != j:
            out = mul(out, [-F(j), F(1)])
            den *= i-j
    return scale(out, 1/den)


def geometry(s, n):
    u = max(s-n-1, 0)
    L = max(n-s+1, 0)
    D = min(s-1, n)
    assert L+D == n
    return u, L, D


def numerator_coefficients(g, q, s, stop):
    # Coefficients of (1-qz)^s * sum g_j z^j, through `stop`.
    return [sum((F(comb(s, r))*(-q)**r*g[j-r]
                 for r in range(s+1) if 0 <= j-r < len(g)), F(0))
            for j in range(stop+1)]


def check_interpolation(s, n, q, h, atoms):
    u, L, D = geometry(s, n)
    assert len(h)-1 <= D and len(atoms) == L
    omega = omega_poly(u)
    nodes = list(range(L, n+1))
    g = list(atoms)
    g += [q**j*value(omega, F(j))*value(h, F(j))
          for j in range(L, n+12)]
    W = [F(0)]
    for i in nodes:
        W = add(W, scale(lagrange(nodes, i),
                         g[i]*q**(n-i)/value(omega, F(i))))
    assert W == scale(h, q**n)
    for j in range(n+1, n+12):
        assert g[j] == q**(j-n)*value(omega, F(j))*value(W, F(j))
    coeff = numerator_coefficients(g, q, s, n+10)
    assert all(coeff[j] == 0 for j in range(n+1, n+11))
    # At q=0 the interpolation becomes g_n times L_n/omega(n),
    # and the coefficients after n vanish, for either degree ordering.
    wzero = [F(0)]
    for i in nodes:
        wzero = add(wzero, scale(lagrange(nodes, i),
                                 F(i+1) if i == n else F(0)))
    assert wzero == scale(lagrange(nodes, n), F(n+1))
    return u, L, D


def check_weight_and_grid():
    # n<s with a genuine quadratic weight; and the boundary n=s-1.
    for s, n, q, h in [(5, 2, F(2, 5), [F(1), F(3), F(2)]),
                       (3, 2, F(1, 3), [F(3), F(1), F(1)])]:
        u, L, D = check_interpolation(s, n, q, h, [])
        assert L == 0 and D == n
        omega = omega_poly(u)
        assert value(omega, F(0)) == 1
        # Partial fractions of orders s-n,...,s divide by omega,
        # leaving every polynomial degree 0,...,n in the basis.
        for r in range(s-n, s+1):
            ratio = [F(1)]
            for k in range(u+1, r):
                ratio = mul(ratio, [F(k), F(1)])
                ratio = scale(ratio, F(1, k))
            binomial_poly = [F(1)]
            for k in range(1, r):
                binomial_poly = mul(binomial_poly, [F(k), F(1)])
            binomial_poly = scale(binomial_poly, F(1, factorial(r-1)))
            assert mul(omega, ratio) == binomial_poly
            assert len(ratio)-1 == r-(s-n)
    # n>s: polynomial part has exactly L=n-s+1 free atoms.
    for s, n, q, h, atoms in [
        (2, 5, F(3, 7), [F(2), F(1)], [F(1, 10), F(1, 8), F(1, 6), F(1, 7)]),
        (2, 3, F(1, 2), [F(4), F(2)], [F(1, 3), F(1, 5)])]:
        u, L, D = check_interpolation(s, n, q, h, atoms)
        assert u == 0 and L == n-s+1 and D == s-1
    print("Weighted interpolation, numerator degree, q=0 boundary: exact")


def stirling2(n, k):
    a = [[0]*(n+1) for _ in range(n+1)]
    a[0][0] = 1
    for i in range(1, n+1):
        for j in range(1, i+1):
            a[i][j] = a[i-1][j-1]+j*a[i-1][j]
    return a[n][k]


def scaled_sum_delta(m, exponent, L):
    """Polynomial delta^exponent sum_{x>=L}x^m(1-delta)^x.

    Requires exponent>=m+1. The geometric power-sum identity removes
    its denominator exactly. We use 0^0=1.
    """
    assert exponent >= m+1
    if m == 0:
        out = shift([F(1)], exponent-1)  # sum from x=0
    else:
        out = [F(0)]
        for j in range(1, m+1):
            term = [F(1)]
            for _ in range(j):
                term = mul(term, [F(1), F(-1)])
            term = scale(shift(term, exponent-j-1),
                         F(stirling2(m, j)*factorial(j)))
            out = add(out, term)
    for x in range(L):
        term = [F(1)]
        for _ in range(x):
            term = mul(term, [F(1), F(-1)])
        out = add(out, scale(shift(term, exponent), -F(x**m)))
    return out


def scaled_tail_limit(L, u, A, moment):
    omega = omega_poly(u)
    out = [F(0)]
    for r, wr in enumerate(omega):
        for k, ak in enumerate(A):
            exponent = moment+u+1+k
            power = moment+r+k
            out = add(out, scale(scaled_sum_delta(power, exponent, L), wr*ak))
    predicted = sum((ak*factorial(moment+u+k)/factorial(u)
                     for k, ak in enumerate(A)), F(0))
    assert out[0] == predicted
    return predicted


def check_limit():
    # n<s: u=2, L=0, H_delta(x)/norm=A(delta*x),
    # A(y)=((y-2)^2+1)/5>0; norm=max(5,4,1)=5.
    lower = [scaled_tail_limit(0, 2, [F(1), F(-4, 5), F(1, 5)], j)
             for j in range(3)]
    assert lower == [F(1), F(27, 5), F(36)]
    # n>s: free atoms 0..3, tail L=4, u=0, A(y)=1+y>0.
    upper = [scaled_tail_limit(4, 0, [F(1), F(1)], j)
             for j in range(3)]
    assert upper == [F(2), F(3), F(8)]
    # Thus a bounded p-th moment makes lower tail moments vanish:
    # the ratios have an explicit positive factor delta^(p-j).
    assert all(lower[j] > 0 and upper[j] > 0 for j in range(3))
    print("q->1 scaled moments via exact delta polynomials:", lower, upper)


def check_facets():
    # n=s+1, k=1, p=2, R=1. Atoms 0,1; geometric tail starts 2.
    # Conditional tail X=2+Y, P(Y=m)=(1-q)q^m.
    for q in (F(1, 2), F(9, 10), F(99, 100)):
        delta = 1-q
        mu1 = 1+1/delta
        mu_f2 = 2/delta**2
        mu2 = mu_f2+mu1
        # Facet through atom 1 and the tail: F=1-X,
        # E_Pois F=0 but E_Pois[X F]=-1 at R=1.
        xi1 = (mu1-mu2)/(1-mu1)
        assert xi1 == 2/delta > 1
        assert (1-mu1)-(mu1-mu2)/xi1 == 0
        pois_f = 1-1
        pois_xf = 1-2
        assert pois_f-pois_xf/xi1 == 1/xi1 > 0
        # Other tail facet through atom 0: F=X and E_Pois F=1>0.
        xi0 = mu2/mu1
        assert xi0 > 2
        assert mu1-mu2/xi0 == 0
        assert 1-2/xi0 > 0
        # Facet through both atoms, not the tail: F=X(X-1).
        assert mu_f2 > 0 and F(1) > 0  # E_Pois F=R^2=1.
        # Direct barycentric witness inside the triangle.
        wt = 1/mu_f2
        w1 = 1-wt*mu1
        w0 = 1-w1-wt
        assert w0 == delta/2 and w0 > 0 and w1 > 0 and wt > 0
        assert w0+w1+wt == 1 and w1+wt*mu1 == 1 and wt*mu_f2 == 1
    # n=s gives k=0<p-1: atoms only at 0 cannot give E[(X)_1]=R>0.
    # n<s has no free atoms, so q->1 collapse would lose mass entirely.
    _, L_equal, _ = geometry(2, 2)
    _, L_less, _ = geometry(5, 2)
    assert L_equal == 1 and max(range(L_equal)) == 0 < F(1)
    assert L_less == 0 < F(1)  # limiting atom mass 0 versus target mass 1
    # A no-tail facet with two interior atom roots (k=3, p=2).
    f = [F(2), F(-3), F(1)]  # (x-1)(x-2)
    assert [value(f, F(j)) for j in range(4)] == [2, 0, 0, 2]
    assert value(f, F(4)) > 0
    assert 2-3*1+(1**2+1) == 1  # E_Pois(1) F=1.
    # Polynomial terminal facet: n=3,p=2,R=2. F=X(3-X) is
    # nonnegative on {0,1,2,3}, negative after 3, and E_Pois F=0.
    # The supporting law has masses 1/3 at 0 and 2/3 at 3: it must
    # use the terminal site. F/(3-X)=X is positive in Poisson mean.
    terminal = [F(0), F(3), F(-1)]
    assert [value(terminal, F(j)) for j in range(4)] == [0, 2, 2, 0]
    assert value(terminal, F(4)) < 0
    assert 3*2-(2**2+2) == 0
    assert F(1, 3)+F(2, 3) == 1
    assert F(2, 3)*3 == 2 and F(2, 3)*3*2 == 2**2
    assert F(1, 3)*0+F(2, 3)*3 == 2  # E F/(3-X)=E X=2.
    print("Facet signs, zero-Poisson-expectation edge, barycentric witness: exact")


def main():
    check_weight_and_grid()
    check_limit()
    check_facets()
    print("All rectangular examples passed.")


if __name__ == "__main__":
    main()
