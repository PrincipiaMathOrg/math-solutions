"""Exact checks for the type-A minuscule Turan zero asymptotics.

The spectral-edge constant is enclosed using rational Taylor bounds for
trigonometric and hyperbolic functions plus a rational Machin interval for pi.
The analytic uniqueness/monotonicity of h(b) is an input from the derivation in
Zeros.tex; this program certifies opposite endpoint signs of h minus pi and the
resulting constant interval. Polynomial identities are checked independently
with Fraction coefficients for m=2,...,18 (configurable).

Python 3.10+ standard library only. All checks use explicit exceptions and
remain active under ``python -O``. No float is used in the certification.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from math import comb, factorial


ZERO = Fraction(0)
ONE = Fraction(1)
TRIG_TERMS = 38
THETA_GRID = 10**22


def require(actual: object, expected: object, label: str) -> None:
    if actual != expected:
        raise AssertionError(f"{label}: got {actual!r}; expected {expected!r}")


def interval_series(kind: str, x: Fraction, terms: int = TRIG_TERMS) -> tuple[Fraction, Fraction]:
    """Rational enclosure from a power series and a geometric tail bound.

    The ratio of successive absolute omitted terms is at most
    x^2/((p+1)(p+2)), where p is the first omitted exponent. For cosh/sinh
    the tail is positive; for cos/sin its absolute value is bounded.
    """
    if x < 0:
        raise ValueError("this certificate only evaluates nonnegative arguments")
    odd = kind in ("sin", "sinh")
    alternating = kind in ("sin", "cos")
    if kind not in ("sin", "cos", "sinh", "cosh"):
        raise ValueError(f"unknown series {kind}")
    offset = int(odd)
    total = ZERO
    for k in range(terms):
        exponent = 2 * k + offset
        sign = -1 if alternating and k % 2 else 1
        total += sign * x**exponent / factorial(exponent)
    next_exponent = 2 * terms + offset
    first_omitted = x**next_exponent / factorial(next_exponent)
    ratio = x * x / ((next_exponent + 1) * (next_exponent + 2))
    if ratio >= ONE:
        raise AssertionError("Taylor tail ratio is not below one")
    tail = first_omitted / (ONE - ratio)
    return (total - tail, total + tail) if alternating else (total, total + tail)


def arctan_inverse_interval(q: int, terms: int) -> tuple[Fraction, Fraction]:
    """Alternating arctan(1/q) series with a signed first-omitted bound."""
    if q < 2:
        raise ValueError("q must be at least two")
    total = sum((Fraction((-1) ** k, (2 * k + 1) * q ** (2 * k + 1))
                 for k in range(terms)), ZERO)
    omitted = Fraction(1, (2 * terms + 1) * q ** (2 * terms + 1))
    return (total, total + omitted) if terms % 2 == 0 else (total - omitted, total)


def pi_interval() -> tuple[Fraction, Fraction]:
    """Machin: pi=16 atan(1/5)-4 atan(1/239), all bounds rational."""
    a_lo, a_hi = arctan_inverse_interval(5, 25)
    b_lo, b_hi = arctan_inverse_interval(239, 10)
    return 16 * a_lo - 4 * b_hi, 16 * a_hi - 4 * b_lo


def rational_decimal(text: str) -> Fraction:
    return Fraction(text)


def theta_bracket(b: Fraction) -> tuple[Fraction, Fraction]:
    """Enclose theta=arccos(b/sinh b) by monotone rational bisection."""
    sinh_lo, sinh_hi = interval_series("sinh", b)
    if sinh_lo <= b:
        raise AssertionError("sinh(b)>b was not certified")
    target_lo, target_hi = b / sinh_hi, b / sinh_lo
    lower, upper = 0, 2 * THETA_GRID

    def position(index: int) -> int:
        theta = Fraction(index, THETA_GRID)
        cos_lo, cos_hi = interval_series("cos", theta)
        if cos_lo > target_hi:
            return -1  # theta is below the desired angle
        if cos_hi < target_lo:
            return 1   # theta is above the desired angle
        return 0

    require(position(lower), -1, "theta lower initial sign")
    require(position(upper), 1, "theta upper initial sign")
    while upper - lower > 1:
        middle = (lower + upper) // 2
        side = position(middle)
        if side == -1:
            lower = middle
        elif side == 1:
            upper = middle
        else:
            # Certified enclosures may overlap at a grid point. Enlarge by
            # one grid step and verify the two strict endpoint inequalities.
            lower, upper = middle - 1, middle + 1
            if position(lower) != -1 or position(upper) != 1:
                raise AssertionError("theta grid too coarse for interval comparison")
            break
    require(position(lower), -1, "theta certified lower sign")
    require(position(upper), 1, "theta certified upper sign")
    return Fraction(lower, THETA_GRID), Fraction(upper, THETA_GRID)


def h_interval(b: Fraction, pi: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Bound h(b)=cosh(b)sin(theta(b))-theta(b)-pi."""
    theta_lo, theta_hi = theta_bracket(b)
    if not ZERO < theta_lo < theta_hi < pi[0] / 2:
        raise AssertionError("theta interval is outside (0, pi/2)")
    cosh_lo, cosh_hi = interval_series("cosh", b)
    sin_lo, _ = interval_series("sin", theta_lo)
    _, sin_hi = interval_series("sin", theta_hi)
    lower = cosh_lo * sin_lo - theta_hi - pi[1]
    upper = cosh_hi * sin_hi - theta_lo - pi[0]
    return lower, upper, theta_lo, theta_hi


def decimal_floor(value: Fraction, places: int) -> int:
    return value.numerator * 10**places // value.denominator


def format_scaled(value: int, places: int) -> str:
    sign = "-" if value < 0 else ""
    whole, fraction = divmod(abs(value), 10**places)
    return f"{sign}{whole}.{fraction:0{places}d}"


def certify_edge() -> None:
    pi = pi_interval()
    b_lo = rational_decimal("2.2507286116018")
    b_hi = rational_decimal("2.2507286116019")
    h_lo_interval = h_interval(b_lo, pi)
    h_hi_interval = h_interval(b_hi, pi)
    if h_lo_interval[1] >= 0:
        raise AssertionError("h(b_lo)<pi was not certified")
    if h_hi_interval[0] <= 0:
        raise AssertionError("h(b_hi)>pi was not certified")

    # h is strictly increasing by the analytic derivative in Zeros.tex.
    # theta(b) is increasing, so the following interval includes the root's a.
    a_lo = pi[0] + h_lo_interval[2]
    a_hi = pi[1] + h_hi_interval[3]
    constant_lo = (a_lo * a_lo - b_hi * b_hi) / 4
    constant_hi = (a_hi * a_hi - b_lo * b_lo) / 4
    if constant_lo >= constant_hi:
        raise AssertionError("invalid edge interval")
    for places in (10, 11, 12):
        if decimal_floor(constant_lo, places) != decimal_floor(constant_hi, places):
            raise AssertionError(f"edge interval does not fix {places} decimals")
    rounded_lo = decimal_floor(constant_lo * 10**10 + Fraction(1, 2), 0)
    rounded_hi = decimal_floor(constant_hi * 10**10 + Fraction(1, 2), 0)
    require(rounded_lo, rounded_hi, "edge rounded to ten decimals")
    print("Exact sign certificate: h(2.2507286116018)<pi<h(2.2507286116019)")
    print("Exact edge interval, outward at 12 decimals:",
          format_scaled(decimal_floor(constant_lo, 12), 12), "< C <",
          format_scaled(decimal_floor(constant_hi, 12) + 1, 12))
    print("C rounded to 10 decimals:", format_scaled(rounded_lo, 10))


def poly_trim(a: list[Fraction]) -> list[Fraction]:
    result = a[:]
    while len(result) > 1 and result[-1] == ZERO:
        result.pop()
    return result


def poly_add(a: list[Fraction], b: list[Fraction], scale=ONE) -> list[Fraction]:
    result = [ZERO] * max(len(a), len(b))
    for i, value in enumerate(a):
        result[i] += value
    for i, value in enumerate(b):
        result[i] += scale * value
    return poly_trim(result)


def poly_multiply(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    result = [ZERO] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return poly_trim(result)


def poly_power_linear(sign: int, degree: int) -> list[Fraction]:
    return [Fraction(comb(degree, k) * sign**k) for k in range(degree + 1)]


def n_polynomial(n: int) -> list[Fraction]:
    if n == 1:
        return [ZERO]
    result = [ZERO] * n
    for k in range(1, n):
        result[k] = Fraction(k * (n - k) * comb(2 * n + 2, 2 * k + 1), 4 * n + 2)
    return poly_trim(result)


def chebyshev_u(degree: int) -> list[Fraction]:
    if degree == 0:
        return [ONE]
    previous, current = [ONE], [ZERO, Fraction(2)]
    for _ in range(1, degree):
        two_w_current = [ZERO] + [2 * item for item in current]
        previous, current = current, poly_add(two_w_current, previous, -ONE)
    return current


def cleared_chebyshev(n: int) -> list[Fraction]:
    """(1-x)^(n-1) U_(n-1)((1+x)/(1-x))."""
    u = chebyshev_u(n - 1)
    result = [ZERO] * n
    for degree, coefficient in enumerate(u):
        plus = poly_power_linear(1, degree)
        minus = poly_power_linear(-1, n - 1 - degree)
        term = poly_multiply(plus, minus)
        result = poly_add(result, term, coefficient)
    return result


def source_polynomial(m: int) -> list[Fraction]:
    """Right side of q359743.tex (source identity), divided by 64."""
    first = [Fraction(2 * comb(4 * m, 2 * k)) for k in range(2 * m + 1)]
    quartic = [ONE, Fraction(8 * m * m - 2), ONE]
    second = poly_multiply(quartic, poly_power_linear(-1, 2 * m - 2))
    return [value / 64 for value in poly_add(first, second, -2)]


def check_polynomials(max_m: int) -> None:
    for m in range(2, max_m + 1):
        direct = poly_add(poly_multiply(n_polynomial(m), n_polynomial(m)),
                          poly_multiply(n_polynomial(m + 1), n_polynomial(m - 1)), -ONE)
        require(direct, source_polynomial(m), f"source binomial identity m={m}")
        cleared = cleared_chebyshev(m)
        bracket = poly_add(poly_multiply(cleared, cleared),
                           poly_power_linear(-1, 2 * m - 2), Fraction(-m * m))
        transformed = [ZERO] + [value / 4 for value in bracket]
        require(direct, poly_trim(transformed), f"Chebyshev transform m={m}")
    print(f"Exact polynomial identities: m=2..{max_m}, binomial/source/Chebyshev all equal")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-m", type=int, default=18,
                        help="largest m for exact polynomial checks (default 18)")
    args = parser.parse_args()
    if args.max_m < 2:
        parser.error("--max-m must be at least 2")
    certify_edge()
    check_polynomials(args.max_m)


if __name__ == "__main__":
    main()
