"""Independent exact check of diagonal-avoiding path polynomials.

The generator uses the algebraic Green series from the paper.  Set
U(x,z) = sqrt((1-(1+2z)^2*x)/(1-x)), a=1+2z, and F=sum_m B_m(z)*x^m.
The Green expression simplifies to

  F = (1 + 2z(1+x)/(1-a*x+(1+x)*U))/(1+z).

Rationalizing this denominator gives the coefficient identity in rows().
U is expanded by its differential equation, independently of the
integral-moment K_m/B_m recurrence in strips.py.  Only the standard library
is required.  Integer polynomial coefficients are stored low degree first.
"""

from itertools import zip_longest
import sys


def _combine(*terms):
    """Add (integer multiplier, degree shift, polynomial) triples."""
    size = max((shift + len(p) for _, shift, p in terms), default=0)
    out = [0] * size
    for scalar, shift, poly in terms:
        for i, value in enumerate(poly):
            out[shift + i] += scalar * value
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def _next_radical(n, current, previous):
    """Return [x^(n+1)] U from [x^n] U and [x^(n-1)] U.

    From 2(1-x)(1-a^2*x) U'=(1-a^2)U, a=1+2z:
    2(n+1) u_(n+1) = ((2n+1)+(2n-1)a^2)u_n
                       -2(n-1)a^2 u_(n-1).
    """
    a2 = [1, 4, 4]
    raw = _combine((2 * n + 1, 0, current),
                   *[((2 * n - 1) * c, i, current) for i, c in enumerate(a2)])
    raw = _combine((1, 0, raw),
                   *[(-2 * (n - 1) * c, i, previous) for i, c in enumerate(a2)])
    divisor = 2 * (n + 1)
    out = []
    for value in raw:
        q, rem = divmod(value, divisor)
        assert rem == 0, (n, "radical coefficient", value, divisor)
        out.append(q)
    return out


def _divide_by_p(numerator):
    """Exact quotient by P=(z-1)(1+z)^2=z^3+z^2-z-1."""
    assert len(numerator) >= 4
    quotient = []
    for i in range(len(numerator) - 3):
        q = -numerator[i]
        if i >= 1:
            q -= quotient[i - 1]
        if i >= 2:
            q += quotient[i - 2]
        if i >= 3:
            q += quotient[i - 3]
        quotient.append(q)
    check = _combine((-1, 0, quotient), (-1, 1, quotient),
                     (1, 2, quotient), (1, 3, quotient))
    assert check == numerator, "nonzero remainder in rationalized Green identity"
    return quotient


def rows(limit):
    """Yield (m, [z^k]B_m for k=0..2m), m=2..limit."""
    if limit < 2:
        return
    # U_0=1, U_1=-2z(1+z); construct U_2 with the ODE recurrence.
    u0, u1 = [1], [0, -2, -2]
    u2 = _next_radical(1, u1, u0)
    older, old, current = u0, u1, u2
    h = [1, 5, 7, 3]       # (1+z)^2(1+3z)
    # x^2 coefficient of the Green identity determines B_1 from B_0=1.
    first_radical = _combine((1, 0, u2), (1, 0, u1), (-1, 0, u0))
    first_rhs = _combine((-1, 1, first_radical), (1, 0, [2, 7, 6]))
    first_full = _combine((1, 0, first_rhs),
                          *[(-2 * c, i, [1]) for i, c in enumerate(h)])
    assert all(value % 2 == 0 for value in first_full)
    previous_B = _divide_by_p([value // 2 for value in first_full])
    assert previous_B == [0, 1, 1]
    for m in range(2, limit + 1):
        following = _next_radical(m, current, old)
        # Coefficient of x^(m+1) in
        # 2x(1+z)^2*((z-1)+(1+3z)x)*F(x,z)
        # = 2x(1+z)*((z-1)+(1+3z)x)
        #   + z(1-x^2)*(1-(1+2z)x-(1+x)U(x,z)).
        radical = _combine((1, 0, following), (1, 0, current),
                            (-1, 0, old), (-1, 0, older))
        rhs = _combine((-1, 1, radical))
        if m == 2:  # x^3 coefficient of the finite polynomial on the RHS
            rhs = _combine((1, 0, rhs), (1, 1, [1, 2]))
        full = _combine((1, 0, rhs),
                        *[(-2 * c, i, previous_B) for i, c in enumerate(h)])
        half = []
        for value in full:
            q, rem = divmod(value, 2)
            assert rem == 0, (m, "Green coefficient parity", value)
            half.append(q)
        B = _divide_by_p(half)
        assert len(B) == 2 * m + 1 and B[:2] == [0, 0]
        assert all(value >= 0 for value in B), (m, "negative path count")
        yield m, B
        older, old, current = old, current, following
        previous_B = B


def _combinatorial(d):
    """Direct grid-path DP for small d; no generating-function recurrence."""
    degree = 2 * d - 4
    zero = (0,) * (degree + 1)
    states = {}
    for x in range(2, d + 1):
        for y in range(1, d + 1):
            if x == y:
                states[x, y] = zero
                continue
            if (x, y) == (2, 1):
                states[x, y] = (1,) + (0,) * degree
                continue
            row = [0] * (degree + 1)
            for px in range(2, x):
                for k, value in enumerate(states[px, y][:-1]):
                    row[k + 1] += value
            for py in range(1, y):
                for k, value in enumerate(states[x, py][:-1]):
                    row[k + 1] += value
            states[x, y] = tuple(row)
    return [a + b for a, b in zip(states[d-1, d], states[d, d-1])]


def verify(limit=1283):
    """Compare every row coefficient with strips.py and small grid counts."""
    if not __debug__:
        raise RuntimeError("Run with assertions enabled (no -O).")
    from strips import rows as reference_rows  # reference only; never generates ours
    checked = 0
    for ours, theirs in zip_longest(rows(limit), reference_rows(limit)):
        assert ours is not None and theirs is not None
        m, polynomial = ours
        ref_m, reference = theirs
        assert m == ref_m and polynomial == reference, (m, "row mismatch")
        if m <= 18:
            assert polynomial == _combinatorial(m + 2), (m, "grid mismatch")
        checked += len(polynomial)
        if m % 200 == 0:
            print("Compared rows through m=", m, flush=True)
    print("PASS: independent Green expansion matched", checked,
          "coefficients for m=2..", limit,
          "; direct grid DP matched d=4..20.", flush=True)


if __name__ == "__main__":
    verify(int(sys.argv[1]) if len(sys.argv) > 1 else 1283)
