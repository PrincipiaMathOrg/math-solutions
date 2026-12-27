"""Exact arithmetic checks for selected identities in Exact.tex §§5–7.

Run from anywhere with Python 3: python check_escape.py
Only the Python standard library is used. This is a finite algebra check,
not a proof of the paper's limiting, positivity, or termination claims.
"""

from fractions import Fraction as F
from itertools import permutations
from math import factorial

if not __debug__:
    raise RuntimeError("Run without -O: checks use assert statements")


def trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def add(a, b):
    return trim([(a[i] if i < len(a) else 0) +
                 (b[i] if i < len(b) else 0) for i in range(max(len(a), len(b)))])


def scale(a, c):
    return trim([c * x for x in a])


def mul(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return trim(out)


def value(a, x):
    y = F(0)
    for c in reversed(a):
        y = y * x + c
    return y


def fall(j):
    a = [F(1)]
    for k in range(j):
        a = mul(a, [-F(k), F(1)])
    return a


def falling_coeffs(p):
    """Newton basis coefficients: p(x)=sum c_j (x)_j."""
    n = len(p) - 1
    vals = [value(p, F(i)) for i in range(n + 1)]
    c = []
    for j in range(n + 1):
        c.append(sum(((-1) ** (j-k) * F(factorial(j), factorial(k)*factorial(j-k))
                      * vals[k] for k in range(j + 1)), F(0)) / factorial(j))
    assert sum_polys([scale(fall(j), c[j]) for j in range(n + 1)]) == trim(p)
    return c


def sum_polys(polys):
    out = [F(0)]
    for p in polys:
        out = add(out, p)
    return out


def bell_transform(p, eta):
    return [c * eta ** j for j, c in enumerate(falling_coeffs(p))]


def exp_coeff(eta, j):
    return F(eta ** j, factorial(j)) if j >= 0 else F(0)


def coeff_exp_times(b, eta, n):
    return sum((b[j] * exp_coeff(eta, n-j)
                for j in range(min(n, len(b)-1) + 1)), F(0))


def check_bell():
    # A polynomial with no special roots, and the two grid shapes below.
    shapes = [[F(2), F(-3), F(1), F(1, 2)]]
    shapes += [grid_j([1, 6, 7]), positive_grid_shape()]
    for eta in (-1, 1):
        for p in shapes:
            b = bell_transform(p, eta)
            for j in range(len(p)):
                assert coeff_exp_times(b, eta, j) == eta ** j * value(p, F(j)) / factorial(j)
            # Direct Poisson-series transform through the polynomial degree.
            for j in range(len(p)):
                direct = sum((value(p, F(k)) * eta ** k / factorial(k)
                              * exp_coeff(-eta, j-k) for k in range(j+1)), F(0))
                assert direct == b[j]
            for j in range(len(p), len(p)+5):
                assert coeff_exp_times(b, eta, j) == eta ** j * value(p, F(j)) / factorial(j)
    print("Bell transform, factorial basis, and a_i=eta^i P(i)/i!: exact")


def grid_j(roots):
    p = [F(1)]
    for k in roots:
        p = mul(p, [F(1), -F(1, k)])
    return p


def positive_grid_shape():
    # S'={1,6,7}; add 3/2 after the odd first run, then 1+x.
    return mul(mul(grid_j([1, 6, 7]), [F(1), -F(2, 3)]), [F(1), F(1)])


def check_negative_orientation():
    roots = [1, 3, 6, 8, 11]
    old = [F(1)]
    d = [F(1)]
    for k in roots:
        new = mul(old, [F(1), -F(1, k)])
        bn = bell_transform(new, -1)
        dn = [bn[i] * factorial(i) for i in range(len(bn))]
        for i in range(len(dn)):
            di = d[i] if i < len(d) else F(0)
            dim1 = d[i-1] if i else F(0)
            assert dn[i] == (1-F(i, k))*di + F(i, k)*dim1
        assert dn[0] == 1
        assert all(dn[i] >= dn[i+1] >= 0 for i in range(len(dn)-1))
        old, d = new, dn
    bj = bell_transform(old, -1)
    # BJ-BJ' has nonnegative coefficients; B_-(xJ)=-z(BJ-BJ').
    diff = [bj[i] - ((i+1)*bj[i+1] if i+1 < len(bj) else 0)
            for i in range(len(bj))]
    assert all(x >= 0 for x in diff) and diff[-1] > 0
    xj = mul(old, [F(0), F(1)])
    assert bell_transform(xj, -1) == scale([F(0)] + diff, -1)
    assert bell_transform(scale(xj, -1), -1) == [F(0)] + diff
    # The c0>0, c1<0 case is coefficientwise positive.
    c0, c1 = F(2), F(-3)
    b0 = bell_transform(add(scale(old, c0), scale(xj, c1)), -1)
    assert all(x >= 0 for x in b0) and b0[0] > 0 and b0[-1] > 0
    print("Negative eta orientation and coefficient recurrence: exact")


def stirling2(n, k):
    a = [[0]*(n+1) for _ in range(n+1)]
    a[0][0] = 1
    for i in range(1, n+1):
        for j in range(1, i+1):
            a[i][j] = a[i-1][j-1] + j*a[i-1][j]
    return a[n][k]


def power_sum(q, n):
    """sum_{x>=1} x^n q^x, 0<q<1, by falling factorials."""
    if n == 0:
        return q/(1-q)
    return sum((F(stirling2(n, j)*factorial(j))*q**j/(1-q)**(j+1)
                for j in range(1, n+1)), F(0))


def power_sum_numerator(n):
    """Numerator of S_n(q) over (1-q)^(n+1)."""
    if n == 0:
        return [F(0), F(1)]
    out = [F(0)]
    for j in range(1, n+1):
        term = [F(0)]*j + [F(stirling2(n, j)*factorial(j))]
        for _ in range(n-j):
            term = mul(term, [F(1), F(-1)])
        out = add(out, term)
    return out


def check_determinant():
    # Signed Q=x-3, p=2, free atom: rows 1,2 and columns Q,xQ.
    # Numerators of entries after common denominator (1-q)^(i+j+3).
    def entry_num(i, j):
        n = i+j+2
        return add(power_sum_numerator(n),
                   scale(mul(power_sum_numerator(n-1), [F(1), F(-1)]), -3))
    a, b, c = entry_num(0, 0), entry_num(0, 1), entry_num(1, 1)
    num = add(mul(a, c), scale(mul(b, b), -1))
    expected = [F(0), F(0), F(0), F(4), F(-32), F(40)]
    assert num == expected, (num, expected)
    # For Q^2 and positive weights, Gram is positive at rational q.
    for q in (F(1, 8), F(1, 4), F(3, 4)):
        m = [power_sum(q, k) for k in range(7)]
        def e(i, j):
            n = i+j+1
            return m[n+2]-6*m[n+1]+9*m[n]
        assert e(0,0) > 0 and e(0,0)*e(1,1)-e(0,1)**2 > 0
    # The lowest q^3 term comes only from sites 1,2 outside Z'={3}:
    # (2-1)^2 * (1*Q(1)) * (2*Q(2)) = 4.
    assert num[3] == (2-1)**2 * (1*(1-3))*(2*(2-3)) == 4
    # The other §7 minor (fixed atom): L0=3, delta=0, Q=x-2.
    # Truncate its three-by-three determinant at q^8. Terms beyond q^8
    # cannot affect this coefficient. Sites 1,3,4 give exponent 8.
    def gram_series(i, j, square=False):
        out = [F(0)]*9
        for x in range(1, 9):
            weight = (x-2)**(2 if square else 1)
            out[x] = F(weight*x**(i+j))
        return out
    def det_series(square=False):
        out = [F(0)]
        for perm in permutations(range(3)):
            sign = (-1)**sum(perm[i] > perm[j] for i in range(3) for j in range(i+1,3))
            term = [F(sign)]
            for i in range(3):
                term = mul(term, gram_series(i, perm[i], square))[:9]
            out = add(out, term)[:9]
        return out+[F(0)]*(9-len(out))
    signed, squared = det_series(), det_series(True)
    assert signed[:8] == [0]*8 and signed[8] == -72
    assert squared[:8] == [0]*8 and squared[8] == 144
    assert -72 == (3-1)**2*(4-1)**2*(4-3)**2*((1-2)*(3-2)*(4-2))
    # At the smaller zero of 1-8q+10q^2 the signed matrix loses rank.
    # It lies in (3/20,4/25), where H=(x-3)^2 admits a genuine order-2
    # Poisson-moment law. This is NOT an optimal-radius claim.
    lo, hi = F(3, 20), F(4, 25)
    f = lambda q: 1-8*q+10*q*q
    assert f(lo) > 0 > f(hi)
    A0 = lambda q: power_sum(q, 2)-6*power_sum(q, 1)+9*power_sum(q, 0)
    A1 = lambda q: power_sum(q, 3)-6*power_sum(q, 2)+9*power_sum(q, 1)
    A2 = lambda q: (power_sum(q, 4)-7*power_sum(q, 3)
                    +15*power_sum(q, 2)-9*power_sum(q, 1))
    assert A0(hi)*A2(hi) < F(9, 25)
    assert A1(lo) >= 4*lo == F(3, 5)
    # Positive-coefficient series imply A0(q),A2(q) increase and
    # A1(q)>=4q. Thus c=A2/A1^2 has c*A0<1 at the root. Then
    # g0=1-c*A0>0, E[X]=R=A2/A1, E[(X)_2]=R^2.
    print("Signed Hankel determinant and lowest-exponent Vandermonde: exact")
    print("  det = 4*q^3*(1-8*q+10*q^2)/(1-q)^8")
    print("  second minor L0=3, Q=x-2: first coefficients -72*q^8 (Q), +144*q^8 (Q^2)")
    print("  smaller rank-drop q in (3/20,4/25) supports a feasible law, optimality not assumed")


def solve(a, b):
    """Gauss-Jordan over Q; square matrix, unique solution required."""
    n = len(b)
    rows = [list(map(F, a[i]))+[F(b[i])] for i in range(n)]
    for col in range(n):
        pivot = next((i for i in range(col, n) if rows[i][col]), None)
        if pivot is None:
            raise ArithmeticError("singular exact matrix")
        rows[col], rows[pivot] = rows[pivot], rows[col]
        v = rows[col][col]
        rows[col] = [x/v for x in rows[col]]
        for i in range(n):
            if i != col:
                v = rows[i][col]
                rows[i] = [rows[i][j]-v*rows[col][j] for j in range(n+1)]
    return [row[-1] for row in rows]


def determinant(a):
    n = len(a)
    rows = [list(map(F, row)) for row in a]
    det = F(1)
    for col in range(n):
        pivot = next((i for i in range(col, n) if rows[i][col]), None)
        if pivot is None:
            return F(0)
        if pivot != col:
            rows[col], rows[pivot] = rows[pivot], rows[col]
            det = -det
        v = rows[col][col]
        det *= v
        for i in range(col+1, n):
            c = rows[i][col]/v
            rows[i] = [rows[i][j]-c*rows[col][j] for j in range(n)]
    return det


def check_triangular():
    # A consistent nontrivial pattern: d=2,D=7,e=4,b=7,h=10,L=12.
    # Missing degrees 3,8,9 correspond to S={1,6,7}. The monic U_i
    # below are formal test vectors, NOT claimed to satisfy moments.
    d, D, e, b, h, L, eta = 2, 7, 4, 7, 10, 12, 1
    available = list(range(e, b+1))+list(range(h, L+1))
    rows = list(range(D+1, L+1))
    pivots = [4, 5, 10, 11, 12]
    pstar = positive_grid_shape()
    assert len(pstar)-1 == D-d and value(pstar, F(0)) == 1
    assert all(value(pstar, F(j)) == 0 for j in (1, 6, 7))
    assert value(pstar, F(2)) > 0 and value(pstar, F(8)) > 0
    bstar = bell_transform(pstar, eta)
    assert bstar[-1] > 0 and all(value(pstar, F(i)) >= 0 for i in range(0, 32))
    u0 = {i: F(value(pstar, F(i-d)), factorial(i-d)) for i in available}
    def matrix_entry(k, i, t):
        # t^i U_i(z/t) = z^i + (i+1)t*z^(i-1).
        return exp_coeff(-eta, k-i) + F(i+1)*t*exp_coeff(-eta, k-i+1)
    zero_mat = [[matrix_entry(k, i, F(0)) for i in pivots] for k in rows]
    det = determinant(zero_mat)
    assert det != 0
    early = [[matrix_entry(k, i, F(0)) for i in (4, 5)] for k in (8, 9)]
    assert determinant(early) == det
    for k in rows:
        assert exp_coeff(-eta, k-d) + sum((matrix_entry(k, i, F(0))*u0[i]
                                                   for i in available), F(0)) == 0
    # Deform monic vectors with lower coefficients and solve the exact
    # truncation equations at a rational t, holding free variables fixed.
    t = F(1, 20)
    free = [i for i in available if i not in pivots]
    rhs = [-exp_coeff(-eta, k-d)-sum((matrix_entry(k, i, t)*u0[i]
                                     for i in free), F(0)) for k in rows]
    mat = [[matrix_entry(k, i, t) for i in pivots] for k in rows]
    up = solve(mat, rhs)
    u = dict(u0)
    u.update(zip(pivots, up))
    for k in rows:
        assert exp_coeff(-eta, k-d)+sum((matrix_entry(k, i, t)*u[i]
                                               for i in available), F(0)) == 0
    print("Triangular scaled-system minor and rational deformation: exact")
    print(f"  rows={rows}, pivots={pivots}, determinant at t=0={det}")


def main():
    check_bell()
    check_negative_orientation()
    check_determinant()
    check_triangular()
    print("All selected rational checks passed.")


if __name__ == "__main__":
    main()
