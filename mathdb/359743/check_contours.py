"""Exact finite certificates for Kac--Murdock--Szego type blocks.

See Contours.tex, references [2, Conjecture 4.5] and [3, Theorem 4.1
and Conjecture 5.5]. The script proves polynomial identities for each
tested n, not the Jordan conjectures in those references.

No third-party packages are required. All checks use Fraction and explicit
exceptions, so Python -O does not disable them.
"""

from __future__ import annotations

import argparse
from fractions import Fraction


ZERO = Fraction(0)
ONE = Fraction(1)


def require(actual, expected, label: str) -> None:
    if actual != expected:
        raise AssertionError(f"{label}: got {actual!r}; expected {expected!r}")


def trim(poly: list[Fraction]) -> list[Fraction]:
    result = poly[:]
    while len(result) > 1 and result[-1] == ZERO:
        result.pop()
    return result


def add(a: list[Fraction], b: list[Fraction], multiplier=ONE) -> list[Fraction]:
    result = [ZERO] * max(len(a), len(b))
    for i, value in enumerate(a):
        result[i] += value
    for i, value in enumerate(b):
        result[i] += multiplier * value
    return trim(result)


def multiply(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    result = [ZERO] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return trim(result)


def shift(a: list[Fraction], places: int) -> list[Fraction]:
    return [ZERO] * places + a


def derivative(a: list[Fraction]) -> list[Fraction]:
    return trim([i * a[i] for i in range(1, len(a))] or [ZERO])


def divide(a: list[Fraction], b: list[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
    """Polynomial long division over Q, ascending coefficients."""
    numerator, denominator = trim(a), trim(b)
    if denominator == [ZERO]:
        raise ZeroDivisionError("zero polynomial divisor")
    quotient = [ZERO] * max(1, len(numerator) - len(denominator) + 1)
    while len(numerator) >= len(denominator) and numerator != [ZERO]:
        offset = len(numerator) - len(denominator)
        coefficient = numerator[-1] / denominator[-1]
        quotient[offset] += coefficient
        numerator = add(numerator, shift([coefficient * value for value in denominator], offset), -ONE)
    return trim(quotient), numerator


def gcd_degree(a: list[Fraction], b: list[Fraction]) -> int:
    while b != [ZERO]:
        _, remainder = divide(a, b)
        a, b = b, remainder
    return len(a) - 1


def chebyshev_u(degree: int) -> list[Fraction]:
    if degree == 0:
        return [ONE]
    previous, current = [ONE], [ZERO, Fraction(2)]
    for _ in range(1, degree):
        previous, current = current, add([2 * x for x in shift(current, 1)], previous, -ONE)
    return current


def chebyshev_t(degree: int) -> list[Fraction]:
    if degree == 0:
        return [ONE]
    previous, current = [ONE], [ZERO, ONE]
    for _ in range(1, degree):
        previous, current = current, add([2 * x for x in shift(current, 1)], previous, -ONE)
    return current


def half_angle_polynomial(degree: int, symmetric: bool) -> list[Fraction]:
    """cos((j+1/2)z)/cos(z/2) or sin((j+1/2)z)/sin(z/2)."""
    if degree == 0:
        return [ONE]
    previous = [ONE]
    current = [Fraction(-1 if symmetric else 1), Fraction(2)]
    for _ in range(1, degree):
        previous, current = current, add([2 * x for x in shift(current, 1)], previous, -ONE)
    return current


def rational_map(n: int, kind: int) -> tuple[list[Fraction], list[Fraction], int]:
    """Reduced R_kind(w)=P(w)/Q(w), with expected quotient dimension."""
    if n % 2:
        half = n // 2
        numerator, denominator = ((chebyshev_u(half), chebyshev_u(half - 1))
                                  if kind == 1 else
                                  (chebyshev_t(half + 1), chebyshev_t(half)))
    else:
        half = n // 2
        numerator = half_angle_polynomial(half, kind == 2)
        denominator = half_angle_polynomial(half - 1, kind == 2)
    dimension = n // 2 if kind == 1 else (n + 1) // 2
    require(len(numerator) - 1, dimension, f"R degree n={n}, kind={kind}")
    require(gcd_degree(numerator, denominator), 0, f"R cancellation n={n}, kind={kind}")
    return numerator, denominator, dimension


def determinant(matrix: list[list[Fraction]]) -> Fraction:
    """Gaussian elimination over Q."""
    size = len(matrix)
    a = [row[:] for row in matrix]
    answer = ONE
    for col in range(size):
        pivot = next((row for row in range(col, size) if a[row][col]), None)
        if pivot is None:
            return ZERO
        if pivot != col:
            a[col], a[pivot] = a[pivot], a[col]
            answer = -answer
        value = a[col][col]
        answer *= value
        for row in range(col + 1, size):
            if a[row][col] == ZERO:
                continue
            ratio = a[row][col] / value
            for j in range(col, size):
                a[row][j] -= ratio * a[col][j]
    return answer


def type_block(n: int, rho: Fraction, kind: int) -> list[list[Fraction]]:
    """K_n(rho) in an inversion-odd/even basis, including the center."""
    pairs = n // 2
    sign = -1 if kind == 1 else 1
    dimension = pairs + int(kind == 2 and n % 2 == 1)
    block = [[ZERO] * dimension for _ in range(dimension)]
    for i in range(pairs):
        for j in range(pairs):
            block[i][j] = rho ** abs(i - j) + sign * rho ** (n - 1 - i - j)
    if kind == 2 and n % 2:
        for i in range(pairs):
            block[i][pairs] = rho ** (pairs - i)
            block[pairs][i] = 2 * rho ** (pairs - i)
        block[pairs][pairs] = ONE
    return block


def quotient_u_matrix(n: int, kind: int, rho: Fraction) -> list[list[Fraction]]:
    """Multiplication by sigma_k U_(n-1) in Q[w]/(P-rho Q)."""
    p, q, dimension = rational_map(n, kind)
    relation = add(p, q, -rho)
    u = chebyshev_u(n - 1)
    sign = -1 if kind == 1 else 1
    matrix = [[ZERO] * dimension for _ in range(dimension)]
    for column in range(dimension):
        _, remainder = divide(shift(u, column), relation)
        for row, value in enumerate(remainder):
            matrix[row][column] = sign * value
    return matrix


def characteristic_value(block: list[list[Fraction]], lam: Fraction) -> Fraction:
    return determinant([[lam * int(i == j) - value for j, value in enumerate(row)]
                        for i, row in enumerate(block)])


def derivative_certificate(n: int, kind: int) -> tuple[int, list[Fraction]]:
    p, q, dimension = rational_map(n, kind)
    h = add(multiply(derivative(p), q), multiply(p, derivative(q)), -ONE)
    require(len(h) - 1, 2 * dimension - 2,
            f"derivative numerator degree n={n}, kind={kind}")
    sign = -1 if kind == 1 else 1
    target = add([Fraction(n)], chebyshev_u(n - 1), Fraction(sign))
    quotient, remainder = divide(target, h)
    require(remainder, [ZERO], f"derivative divisibility n={n}, kind={kind}")
    if n % 2 and kind == 1:
        expected = [ONE, ZERO, -ONE]
    elif n % 2 and kind == 2:
        expected = [ONE]
    elif kind == 1:
        expected = [ONE, -ONE]
    else:
        expected = [ONE, ONE]
    require(len(quotient), len(expected), f"boundary quotient degree n={n}, kind={kind}")
    scale = quotient[0]
    if scale == ZERO:
        raise AssertionError(f"zero boundary quotient n={n}, kind={kind}")
    require(quotient, [scale * value for value in expected],
            f"boundary quotient shape n={n}, kind={kind}")
    return dimension, quotient


def grid_certificate(n: int, kind: int) -> int:
    """A determining grid for degree <=d in lambda, <=d(n-1) in rho.

    Every K-block entry has rho degree at most n-1. In the quotient, P-rho Q
    has a constant leading coefficient; reducing U_(n-1) w^j (j<d) needs at
    most n-1 leading-term cancellations. Each can raise rho degree by at
    most one. A d-by-d determinant thus has rho degree at most d(n-1).
    """
    _, _, dimension = rational_map(n, kind)
    rho_degree_bound = dimension * (n - 1)
    checked = 0
    for rho_value in [-1] + list(range(rho_degree_bound + 1)):
        rho = Fraction(rho_value)
        block = type_block(n, rho, kind)
        quotient = quotient_u_matrix(n, kind, rho)
        require(len(block), dimension, f"block dimension n={n}, kind={kind}, rho={rho}")
        for lam_value in range(dimension + 1):
            lam = Fraction(lam_value)
            require(characteristic_value(block, lam), characteristic_value(quotient, lam),
                    f"characteristic grid n={n}, kind={kind}, rho={rho}, lambda={lam}")
            checked += 1
    return checked


def singular_certificate(n: int, kind: int) -> None:
    """Known rank-one forms at rho=+1,-1 and identity at rho=0."""
    dimension = n // 2 if kind == 1 else (n + 1) // 2
    for rho_value in (0, 1, -1):
        block = type_block(n, Fraction(rho_value), kind)
        if rho_value == 0:
            expected = lambda lam: (lam - 1) ** dimension
        else:
            active = (kind == 2) if rho_value == 1 else (kind == (2 if n % 2 else 1))
            expected = (lambda lam: lam ** (dimension - 1) * (lam - n)) if active else (lambda lam: lam ** dimension)
        for lam_value in range(dimension + 1):
            lam = Fraction(lam_value)
            require(characteristic_value(block, lam), expected(lam),
                    f"singular rank n={n}, kind={kind}, rho={rho_value}, lambda={lam}")


def check_n3_type1() -> None:
    p, q, _ = rational_map(3, 1)
    require(p, [ZERO, Fraction(2)], "n=3 type-1 R numerator")
    require(q, [ONE], "n=3 type-1 R denominator")
    for rho_value in range(-4, 5):
        rho = Fraction(rho_value)
        quotient = quotient_u_matrix(3, 1, rho)
        require(quotient, [[ONE - rho * rho]], f"n=3 lambda=1-rho^2, rho={rho}")
    # For norm level H>1, |rho^2-1|=H has the unique positive radius
    # R(theta)^2 = cos(2theta)+sqrt(H^2-sin^2(2theta)). This continuous
    # positive radial graph is a Jordan curve. H denotes an eigenvalue-modulus
    # level here; it is unrelated to the matrix size n=3.


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=10,
                        help="largest matrix size; default 10, minimum 3")
    args = parser.parse_args()
    if args.max_n < 3:
        parser.error("--max-n must be at least 3")
    derivative_checks = grid_points = 0
    for n in range(3, args.max_n + 1):
        for kind in (1, 2):
            dimension, quotient = derivative_certificate(n, kind)
            singular_certificate(n, kind)
            grid_points += grid_certificate(n, kind)
            derivative_checks += 1
            print(f"n={n:2d}, type={kind}, dim={dimension}, "
                  f"(n+sigma U)/num(R')={quotient}")
    check_n3_type1()
    print(f"OK: {derivative_checks} derivative identities; {grid_points} exact "
          "characteristic determinant comparisons, including rho=0,+1,-1; "
          "n=3 type-1 lambda=1-rho^2.")


if __name__ == "__main__":
    main()
