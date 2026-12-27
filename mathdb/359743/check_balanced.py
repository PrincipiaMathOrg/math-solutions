"""Exact polynomial checks for balanced type-A Turan products (no dependencies).

All identities use integers or Fraction. This script is an audit of the
algebraic overlap used in Section 5 of Balanced.tex; it does not locate complex roots.
"""

from __future__ import annotations

from collections import defaultdict
from fractions import Fraction
from math import comb


class Poly:
    """Sparse polynomial in (t, u, d) with integer coefficients."""

    def __init__(self, terms=None):
        self.terms = {key: value for key, value in (terms or {}).items() if value}

    @staticmethod
    def constant(value):
        return Poly({(0, 0, 0): value})

    @staticmethod
    def variable(index):
        powers = [0, 0, 0]
        powers[index] = 1
        return Poly({tuple(powers): 1})

    def __add__(self, other):
        other = other if isinstance(other, Poly) else Poly.constant(other)
        result = defaultdict(int, self.terms)
        for key, value in other.terms.items():
            result[key] += value
        return Poly(result)

    __radd__ = __add__

    def __neg__(self):
        return Poly({key: -value for key, value in self.terms.items()})

    def __sub__(self, other):
        return self + -other

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        other = other if isinstance(other, Poly) else Poly.constant(other)
        result = defaultdict(int)
        for a, ca in self.terms.items():
            for b, cb in other.terms.items():
                result[tuple(x + y for x, y in zip(a, b))] += ca * cb
        return Poly(result)

    __rmul__ = __mul__

    def eval(self, t, u, d):
        return sum(value * t**a * u**b * d**c for (a, b, c), value in self.terms.items())

    def translate(self, t0, u0, d0):
        """Re-expand at (t+t0,u+u0,d+d0) in the monomial basis."""
        result = defaultdict(int)
        for (a, b, c), value in self.terms.items():
            for i in range(a + 1):
                for j in range(b + 1):
                    for k in range(c + 1):
                        result[(i, j, k)] += (value * comb(a, i) * t0**(a - i)
                                               * comb(b, j) * u0**(b - j)
                                               * comb(c, k) * d0**(c - k))
        return Poly(result)


def require(actual, expected, label):
    if actual != expected:
        raise AssertionError(f"{label}: got {actual}, expected {expected}")


def overlap_polynomial():
    t, u, d = (Poly.variable(index) for index in range(3))
    r = u + 1
    m = t + u + 3
    a = r * (r + d)
    denominator = []
    numerator = []
    for k in range(4):
        den = (m - 1 + k) * (m + d - 1 + k)
        denominator.append(den)
        numerator.append(den - a)
    left = numerator[0]
    right = denominator[0]
    for k in (1, 2, 3):
        left *= denominator[k]
        right *= numerator[k]
    return left - right


def overlap_core():
    """Factor P=a*C, where a=r(r+d)>0 and C has lower degree."""
    t, u, d = (Poly.variable(index) for index in range(3))
    r, m = u + 1, t + u + 3
    a = r * (r + d)
    den = [(m - 1 + k) * (m + d - 1 + k) for k in range(4)]
    core = (den[0] * (den[2] * den[3] + den[1] * den[3] + den[1] * den[2])
            - den[1] * den[2] * den[3]
            - a * den[0] * (den[1] + den[2] + den[3])
            + a * a * den[0])
    return a, core


def gegenbauer(degree):
    """C_degree^(2)(w), ascending coefficients in w."""
    if degree == 0:
        return [Fraction(1)]
    first, second = [Fraction(1)], [Fraction(0), Fraction(4)]
    for index in range(1, degree):
        product = [Fraction(0)] + [2 * (index + 2) * value for value in second]
        for offset, value in enumerate(first):
            product[offset] -= (index + 3) * value
        first, second = second, [value / (index + 1) for value in product]
    return second


def evaluate(coefficients, point):
    return sum(value * point**index for index, value in enumerate(coefficients))


def n_polynomial(degree):
    """Defining binomial formula for N_degree(x), ascending coefficients."""
    if degree == 1:
        return [Fraction(0)]
    result = [Fraction(0)] * degree
    for k in range(1, degree):
        result[k] = Fraction(k * (degree - k) * comb(2 * degree + 2, 2 * k + 1), 4 * degree + 2)
    return result


def n_from_gegenbauer(degree):
    """Expand 2x(1-x)^(m-2) C_(m-2)^2((1+x)/(1-x))."""
    p = gegenbauer(degree - 2)
    result = [Fraction(0)] * degree
    for k, value in enumerate(p):
        for plus in range(k + 1):
            for minus in range(degree - 2 - k + 1):
                result[1 + plus + minus] += (2 * value * comb(k, plus)
                                                   * comb(degree - 2 - k, minus)
                                                   * (-1)**minus)
    return result


def ratio_at_one(m, r, d):
    a = Fraction((m-r-1)*(m+d+r-1), (m-1)*(m+d-1))
    v = a
    for shift in (1, 2):
        v *= Fraction((m+shift-r-1)*(m+shift+d+r-1),
                      (m+shift-1)*(m+shift+d-1))
    return a, v


def ratio_at_i(m, r, d):
    """R_m(i), real rational since total Gegenbauer degree is balanced."""
    def at_i(degree):
        coeff = gegenbauer(degree)
        # C_degree^(2)(i) = i^degree * positive rational.
        return sum(value * (-1)**((degree-index)//2)
                   for index, value in enumerate(coeff) if index % 2 == degree % 2)
    return Fraction(at_i(m-r-2) * at_i(m+d+r-2),
                    at_i(m-2) * at_i(m+d-2))


def direct_ratio_from_n(m, r, d, x):
    top = evaluate(n_polynomial(m-r), x) * evaluate(n_polynomial(m+d+r), x)
    bottom = evaluate(n_polynomial(m), x) * evaluate(n_polynomial(m+d), x)
    return top / bottom


def ratio_from_gegenbauer(m, r, d, w):
    top = evaluate(gegenbauer(m-r-2), w) * evaluate(gegenbauer(m+d+r-2), w)
    bottom = evaluate(gegenbauer(m-2), w) * evaluate(gegenbauer(m+d-2), w)
    return top / bottom


def main():
    polynomial = overlap_polynomial()
    factor, core = overlap_core()
    require(polynomial.terms, (factor * core).terms, "overlap factorization")
    negative = sorted((powers, value) for powers, value in polynomial.terms.items() if value < 0)
    print("overlap monomials", len(polynomial.terms), "minimum coefficient",
          min(polynomial.terms.values()), "negative terms", negative[:20])
    for shift in ((1, 0, 0), (0, 2, 0), (0, 1, 1), (0, 0, 4)):
        shifted = core.translate(*shift)
        bad = sorted((powers, value) for powers, value in shifted.terms.items() if value < 0)
        require(bad, [], f"core coefficient positivity after shift {shift}")
        if shifted.terms.get((0, 0, 0), 0) <= 0:
            raise AssertionError(f"nonpositive core constant after shift {shift}")
        print("core shift", shift, "terms", len(shifted.terms),
              "min", min(shifted.terms.values()),
              "constant", shifted.terms[(0, 0, 0)], "negative", bad[:8])
    for t in range(7):
        for u in range(7):
            for d in range(9):
                m, r = t + u + 3, u + 1
                a, v = ratio_at_one(m, r, d)
                _, next_v = ratio_at_one(m + 1, r, d)
                den = 1
                for shift in range(4):
                    den *= (m + shift - 1) * (m + shift + d - 1)
                require(Fraction(polynomial.eval(t, u, d), den), a - next_v,
                        f"overlap evaluation t={t},u={u},d={d}")
    print("overlap evaluations passed")
    for m in range(2, 13):
        require(n_from_gegenbauer(m), n_polynomial(m), f"N_{m} Gegenbauer")
    print("N_m identities passed for m=2..12")
    comparisons = 0
    for r in range(1, 5):
        for d in range(4):
            for m in range(r + 2, r + 7):
                a, v = ratio_at_one(m, r, d)
                require(ratio_from_gegenbauer(m, r, d, Fraction(1)), v,
                        f"R(1) m={m},r={r},d={d}")
                leading = Fraction(2**(m-r-2)*(m-r-1) *
                                   2**(m+d+r-2)*(m+d+r-1),
                                   2**(m-2)*(m-1) *
                                   2**(m+d-2)*(m+d-1))
                require(leading, a, f"R(infinity) m={m},r={r},d={d}")
                for w in (Fraction(2), Fraction(3), Fraction(4)):
                    x = (w - 1) / (w + 1)
                    require(direct_ratio_from_n(m, r, d, x),
                            ratio_from_gegenbauer(m, r, d, w),
                            f"R from N m={m},r={r},d={d},w={w}")
                    comparisons += 1
    print("R formula checks", comparisons, "rational evaluation points")
    for r, d in ((1,0),(1,1),(1,2),(1,3),(2,0)):
        m = r + 2
        a, v = ratio_at_one(m, r, d)
        _, next_v = ratio_at_one(m + 1, r, d)
        print("exception",r,d,"A_m",a,"V_m",v,"V_next",next_v,
              "R_m(i)",ratio_at_i(m,r,d),
              "margin",ratio_at_i(m,r,d)-next_v)
        if not a <= next_v < ratio_at_i(m, r, d):
            raise AssertionError(f"imaginary-axis overlap fails r={r}, d={d}")
        next_a, _ = ratio_at_one(m + 1, r, d)
        if not ratio_at_i(m, r, d) < next_a:
            raise AssertionError(f"upper exceptional endpoint not covered r={r}, d={d}")
    for r in range(1, 12):
        for d in range(12):
            threshold_factor = Fraction(1)
            for h in (1, 2, 3):
                threshold_factor *= Fraction(h * (2 * r + d + h),
                                             (r + h) * (r + d + h))
            require(threshold_factor, ratio_at_one(r + 2, r, d)[1],
                    f"threshold product r={r}, d={d}")
    print("threshold product identity passed for 132 pairs")


if __name__ == "__main__":
    main()
