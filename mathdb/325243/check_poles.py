"""Exact finite checks for Exact.tex, Sections 9--11.

Python 3.10+ standard library only. Run without -O:
    python check_poles.py

The determinant is built from gamma moments independently of the
orthogonal-polynomial Wronskian. Finite cases do not prove Theorem 2.
"""

from fractions import Fraction as Q
from itertools import permutations
from math import factorial

if not __debug__:
    raise RuntimeError("Run without -O: exact checks use assert statements")


def trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def add(a, b):
    return trim([(a[i] if i < len(a) else 0) +
                 (b[i] if i < len(b) else 0)
                 for i in range(max(len(a), len(b)))])


def scale(a, c):
    return trim([c*x for x in a])


def mul(a, b):
    out = [Q(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return trim(out)


def derivative(a):
    return trim([i*a[i] for i in range(1, len(a))] or [Q(0)])


def divide(a, b):
    """Polynomial quotient and remainder over Q."""
    a, b = trim(a), trim(b)
    if b == [0]:
        raise ZeroDivisionError
    quotient = [Q(0)]*max(1, len(a)-len(b)+1)
    rem = list(a)
    while rem != [0] and len(rem) >= len(b):
        degree = len(rem)-len(b)
        c = rem[-1]/b[-1]
        quotient[degree] += c
        rem = add(rem, scale([Q(0)]*degree+list(b), -c))
    return trim(quotient), rem


def gcd(a, b):
    a, b = trim(a), trim(b)
    while b != [0]:
        a, b = b, divide(a, b)[1]
    return scale(a, 1/a[-1])


def determinant(a):
    """Permutation formula, also valid for polynomial entries."""
    n = len(a)
    out = [Q(0)]
    for perm in permutations(range(n)):
        inversions = sum(perm[i] > perm[j]
                         for i in range(n) for j in range(i+1, n))
        term = [Q((-1)**inversions)]
        for i in range(n):
            term = mul(term, a[i][perm[i]])
        out = add(out, term)
    return out


def solve(a, b):
    """Solve a square rational system by independent Gaussian elimination."""
    n = len(b)
    rows = [list(map(Q, a[i]))+[Q(b[i])] for i in range(n)]
    for col in range(n):
        pivot = next((r for r in range(col, n) if rows[r][col]), None)
        if pivot is None:
            raise ArithmeticError("singular moment matrix")
        rows[col], rows[pivot] = rows[pivot], rows[col]
        c = rows[col][col]
        rows[col] = [x/c for x in rows[col]]
        for r in range(n):
            if r != col:
                c = rows[r][col]
                rows[r] = [rows[r][j]-c*rows[col][j]
                           for j in range(n+1)]
    return [row[-1] for row in rows]


def gamma_moment(alpha, k):
    # Integral_0^infty x^k * x^(alpha+1) exp(-x) dx.
    return Q(factorial(alpha+k+1))


def gram(alpha, m):
    return [[gamma_moment(alpha, i+j) for j in range(m)]
            for i in range(m)]


def monic_orthogonal(alpha, degree):
    if degree == 0:
        return [Q(1)]
    a = gram(alpha, degree)
    rhs = [-gamma_moment(alpha, degree+i) for i in range(degree)]
    return solve(a, rhs)+[Q(1)]


def positive_gram_det(alpha, m):
    out = determinant([[[x] for x in row] for row in gram(alpha, m)])
    assert len(out) == 1 and out[0] > 0
    return out[0]


def sturm_real_root_count(p):
    """Number of distinct real roots by exact variations at +/- infinity."""
    seq = [trim(p), derivative(p)]
    while seq[-1] != [0]:
        rem = divide(seq[-2], seq[-1])[1]
        if rem == [0]:
            break
        seq.append(scale(rem, -1))
    def variations(at_minus_infinity):
        signs = []
        for a in seq:
            sign = 1 if a[-1] > 0 else -1
            if at_minus_infinity and (len(a)-1) % 2:
                sign = -sign
            signs.append(sign)
        return sum(signs[i] != signs[i+1] for i in range(len(signs)-1))
    return variations(True)-variations(False)


def check_hankel_and_wronskian():
    cases = 0
    for alpha in (0, 1, 2, 4):
        for m in (1, 2, 3, 4):
            # First construction: determinant of the moment matrix
            # with weight (x-y)^2 x^(alpha+1) exp(-x).
            matrix = []
            for i in range(m):
                row = []
                for j in range(m):
                    k = i+j
                    row.append([gamma_moment(alpha, k+2),
                                -2*gamma_moment(alpha, k+1),
                                gamma_moment(alpha, k)])
                matrix.append(row)
            J = determinant(matrix)
            lead = positive_gram_det(alpha, m)
            assert len(J)-1 == 2*m and J[-1] == lead
            # Second construction: orthogonal polynomials from Gram
            # equations, without using the determinant above.
            pm = monic_orthogonal(alpha, m)
            pp = monic_orthogonal(alpha, m+1)
            W = add(mul(pm, derivative(pp)),
                    scale(mul(derivative(pm), pp), -1))
            assert J == scale(W, lead)
            for degree, p in ((m, pm), (m+1, pp)):
                ode = add(mul([Q(0), Q(1)], derivative(derivative(p))),
                          add(mul([Q(alpha+2), Q(-1)], derivative(p)),
                              scale(p, degree)))
                assert ode == [0]
            # Differentiate the Wronskian, substitute the two ODEs.
            identity = add(mul([Q(0), Q(1)], derivative(W)),
                           add(scale(mul([Q(-alpha-2), Q(1)], W), -1),
                               mul(pm, pp)))
            assert identity == [0]
            assert gcd(W, derivative(W)) == [1]
            assert gcd(pm, pp) == [1]
            assert sturm_real_root_count(J) == 0
            cases += 1
    print(f"Gamma Hankel/Wronskian, degree, ODE, squarefreeness: {cases} exact cases")


def stirling2(n, k):
    table = [[0]*(n+1) for _ in range(n+1)]
    table[0][0] = 1
    for i in range(1, n+1):
        for j in range(1, i+1):
            table[i][j] = table[i-1][j-1]+j*table[i-1][j]
    return table[n][k]


def shifted_power_sum(n, exponent):
    """delta^exponent sum_{x>=1} x^n(1-delta)^x as Q[delta]."""
    assert n >= 1 and exponent >= n+1
    out = [Q(0)]
    for j in range(1, n+1):
        term = [Q(1)]
        for _ in range(j):
            term = mul(term, [Q(1), Q(-1)])
        term = [Q(0)]*(exponent-j-1)+term
        out = add(out, scale(term, Q(stirling2(n, j)*factorial(j))))
    return out


def check_scaled_rows():
    # A signed finite-q example: omega=1, U=x, Q=x-3, hence alpha=2.
    # m_r(q)=sum q^x (x^2-3x)x^r. The q->1 limit is derived from
    # geometric power sums, not from the claimed gamma integral.
    alpha = 2
    def scaled_moment(r):
        return add(shifted_power_sum(r+2, r+3),
                   scale(shifted_power_sum(r+1, r+3), -3))
    for r in range(7):
        scaled = scaled_moment(r)
        assert scaled[0] == Q(factorial(alpha+r))
    # L=3, m=L-1=2, a=y/delta. Form the full finite-q scaled
    # determinant [A|b] at rational y; do not start from J_m.
    # For U=x and Poisson R=1, b_i=E[X^(i+1)]=(1,2,5).
    m, L = 2, 3
    J = determinant([[[gamma_moment(alpha, i+j+2),
                       -2*gamma_moment(alpha, i+j+1),
                       gamma_moment(alpha, i+j)] for j in range(m)]
                     for i in range(m)])
    for y in map(Q, range(5)):
        rows = []
        for i in range(L):
            row = []
            for j in range(m):
                r = i+j
                entry = add(scaled_moment(r+2),
                            add(scale(scaled_moment(r+1), -2*y),
                                scale([Q(0)]+scaled_moment(r+1), -1)))
                entry = add(entry, scale(scaled_moment(r), y*y))
                entry = add(entry, scale([Q(0)]+scaled_moment(r), y))
                row.append(entry)
            row.append([Q(0)]*i+[Q((1, 2, 5)[i])])
            rows.append(row)
        scaled_det = determinant(rows)
        assert scaled_det[0] == sum(J[k]*y**k for k in range(len(J)))
    print("Signed finite-q rows and scaled determinant -> gamma Hankel: exact")


def check_simple_pole():
    # n=m^2, R=n+m, a=m/R, q=m/(m+1). At z=R(w-1),
    # f(z)=(1+z/R)^n/(1-a z) becomes G(w)=w^n/(m+1-mw).
    for m in (1, 2, 3, 4):
        n = m*m
        R = n+m
        a = Q(m, R)
        q = Q(m, m+1)
        assert a == Q(1, m+1)
        assert Q(n, R)+a == 1  # f'(0)
        quadratic = Q(n*(n-1), 2*R*R)+Q(n, R)*a+a*a
        assert quadratic == Q(1, 2)  # [z^2] f(z)
        # The shifted geometric law has mass one, mean and variance R.
        mean = n+q/(1-q)
        variance = q/(1-q)**2
        assert mean == R and variance == R
        assert variance+mean*mean == R*R+R
        # At any larger R'=R+1, the manuscript's necessary inequality
        # (R'-n)^2<=n fails; this is only a sample of the reverse bound.
        assert (R+1-n)**2 > n
    print("Simple pole, perfect-square n=1,4,9,16: exact laws and moments")


def main():
    check_hankel_and_wronskian()
    check_scaled_rows()
    check_simple_pole()
    print("All selected pole checks passed.")


if __name__ == "__main__":
    main()
