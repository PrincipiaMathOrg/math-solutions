#!/usr/bin/env python3
"""Exact finite checks and labeled numerical samples for higher-root sums.

Python 3.10+ standard library only. The program does not read or write files.
Run it directly; failures raise ArithmeticError even under ``python -O``.
"""

from decimal import Decimal, localcontext
from fractions import Fraction
from math import factorial


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ArithmeticError(message)


def floor_root(value: int, degree: int) -> int:
    require(value >= 0 and degree >= 1, "invalid integer-root input")
    low, high = 0, 1
    while high**degree <= value:
        high *= 2
    while high - low > 1:
        mid = (low + high) // 2
        if mid**degree <= value:
            low = mid
        else:
            high = mid
    return low


def prime_factors(value: int) -> dict[int, int]:
    require(value >= 1, "factorization requires a positive integer")
    factors: dict[int, int] = {}
    p = 2
    while p * p <= value:
        if value % p == 0:
            exponent = 0
            while value % p == 0:
                value //= p
                exponent += 1
            factors[p] = exponent
        p = 3 if p == 2 else p + 2
    if value > 1:
        factors[value] = factors.get(value, 0) + 1
    return factors


def least_j(k_power: int, Q: int, power_b: int, M: int) -> int:
    """Least j in [1, M] with Q*j**power_b >= k_power."""
    require(M >= 1 and k_power <= Q * M**power_b, "threshold outside range")
    low, high = 1, M
    while low < high:
        mid = (low + high) // 2
        if Q * mid**power_b >= k_power:
            high = mid
        else:
            low = mid + 1
    return low


def exact_case(N: int, cutoff: Fraction, b: int, d: int) -> tuple[int, int, int]:
    """Check every row/column threshold and the boundary term when b=1."""
    require(N >= 1 and cutoff > 0 and 0 < b < d, "invalid case")
    require(isinstance(cutoff, Fraction), "cutoff must be a Fraction")
    M = (cutoff.numerator * N) // cutoff.denominator
    Q = N ** (d - b)
    roots: list[int] = []
    for j in range(1, M + 1):
        value = Q * j**b
        root = floor_root(value, d)
        require(root**d <= value < (root + 1) ** d,
                f"root endpoint failed: N={N}, j={j}, b/d={b}/{d}")
        roots.append(root)
    F_rows = sum(roots)
    m = floor_root(Q * M**b, d)
    require(m**d <= Q * M**b < (m + 1) ** d,
            f"m endpoint failed: N={N}, b/d={b}/{d}")
    require(m == (roots[-1] if roots else 0),
            f"m does not match the last row: N={N}, b/d={b}/{d}")

    F_columns = 0
    total_powers = 0
    total_remainders = 0
    Z = 0
    for k in range(1, m + 1):
        k_power = k**d
        j0 = least_j(k_power, Q, b, M)
        require(Q * j0**b >= k_power and
                (j0 == 1 or Q * (j0 - 1) ** b < k_power),
                f"column endpoint failed: N={N}, k={k}, b/d={b}/{d}")
        F_columns += M - j0 + 1
        if b == 1:
            total_powers += k_power
            remainder = k_power % Q
            total_remainders += remainder
            Z += int(remainder == 0)
            require(j0 == (k_power + Q - 1) // Q,
                    f"ceiling threshold failed: N={N}, k={k}, d={d}")
    require(F_rows == F_columns,
            f"row-column count failed: N={N}, b/d={b}/{d}")

    if b == 1:
        # Exact rational identity: F = M*m - sum(k**d)/Q + T + Z.
        require(F_rows * Q == M * m * Q - total_powers + total_remainders + Z * Q,
                f"boundary identity failed: N={N}, d={d}")
        factors = prime_factors(N)
        D = 1
        perfect_power_part = 1
        for p, exponent in factors.items():
            D *= p ** (((d - 1) * exponent + d - 1) // d)
            perfect_power_part *= p ** (exponent // d)
        require(N % D == 0 and N // D == perfect_power_part,
                f"D factorization failed: N={N}, d={d}")
        require(Z == m // D,
                f"endpoint count Z failed: N={N}, d={d}")
        if m <= N:
            require(Z <= perfect_power_part,
                    f"bounded-cut endpoint estimate failed: N={N}, d={d}")
    return F_rows, M, m


def check_quarter_coefficients() -> int:
    """Compare the two exact rational linear coefficients at c=2**(-ell)."""
    checked = 0
    for ell in range(3, 9):
        q = 2**ell
        cutoff = Fraction(1, q)
        for N in range(1, 2 * q + 4):
            fractional_cut = cutoff * N - (N // q)
            direct_linear = ((Fraction(1, 2) - fractional_cut) * Fraction(1, 2)
                             - cutoff / 2)
            residue = N % q
            lattice_linear = Fraction(2 ** (ell - 1) - 1 - residue, 2 ** (ell + 1))
            direct_quadratic = Fraction(ell, (ell + 1) * 2 ** (ell + 1))
            from_general_cutoff = Fraction(1, 2 ** (ell + 1)) / Fraction(ell + 1, ell)
            require(direct_linear == lattice_linear and
                    direct_quadratic == from_general_cutoff,
                    f"coefficient mismatch: ell={ell}, N={N}")
            checked += 1
    return checked


def decimal_fraction(value: Fraction) -> Decimal:
    return Decimal(value.numerator) / Decimal(value.denominator)


def euler_maclaurin_zeta_minus(beta: Fraction, K: int) -> Decimal:
    """Numerical approximation to zeta(-beta); not a certified interval."""
    require(0 < beta < 1 and K >= 2, "invalid Euler-Maclaurin input")
    with localcontext() as context:
        context.prec = 60
        b = decimal_fraction(beta)
        s = -b
        kd = Decimal(K)
        result = sum((Decimal(j) ** b for j in range(1, K)), Decimal(0))
        result -= kd ** (1 + b) / (1 + b)
        result += kd**b / 2
        bernoulli = (Fraction(1, 6), Fraction(-1, 30), Fraction(1, 42),
                     Fraction(-1, 30), Fraction(5, 66))
        for order, coefficient in enumerate(bernoulli, start=1):
            k2 = 2 * order
            rising = Decimal(1)
            for j in range(k2 - 1):
                rising *= s + j
            result += (decimal_fraction(coefficient) / factorial(k2) * rising
                       * kd ** (b - k2 + 1))
        return +result


def numerical_centered(N: int, cutoff: Fraction, ell: int,
                       F: int) -> Decimal:
    """Evaluate the centered expression with 60-digit Decimal arithmetic."""
    with localcontext() as context:
        context.prec = 60
        beta = Decimal(1) / ell
        c = decimal_fraction(cutoff)
        cut = cutoff * N
        frac_cut = cut - (cut.numerator // cut.denominator)
        lead = c ** (1 + beta) * Decimal(N) ** 2 / (1 + beta)
        linear = ((Decimal(1) / 2 - decimal_fraction(frac_cut)) * c**beta
                  - c / 2) * N
        return +(Decimal(F) - lead - linear) / (Decimal(N) ** (1 - beta))


def main() -> None:
    cases = 0
    cutoffs = (Fraction(1, 8), Fraction(1, 3), Fraction(2, 5),
               Fraction(3, 7), Fraction(5, 4))
    exponents = ((1, 3), (1, 4), (1, 5), (2, 5), (3, 7))
    for cutoff in cutoffs:
        for b, d in exponents:
            for N in range(1, 97):
                exact_case(N, cutoff, b, d)
                cases += 1
    coefficient_cases = check_quarter_coefficients()
    print(f"EXACT PASS: {cases} general row/column and endpoint cases")
    print(f"EXACT PASS: {coefficient_cases} quarter-cut coefficient comparisons")

    large_cases = [
        (3, Fraction(1, 8), 1000), (3, Fraction(1, 8), 10001),
        (3, Fraction(1, 8), 100007), (4, Fraction(1, 16), 1000),
        (4, Fraction(1, 16), 10001), (4, Fraction(1, 16), 100015),
        (5, Fraction(1, 32), 1000), (5, Fraction(1, 32), 10001),
        (5, Fraction(1, 32), 100031),
        (3, Fraction(1, 3), 10001), (3, Fraction(1, 3), 100003),
        (3, Fraction(2, 5), 10001), (3, Fraction(2, 5), 100003),
        (3, Fraction(5, 4), 10001),
    ]
    zetas = {}
    for ell in (3, 4, 5):
        z64 = euler_maclaurin_zeta_minus(Fraction(1, ell), 64)
        z128 = euler_maclaurin_zeta_minus(Fraction(1, ell), 128)
        zetas[ell] = z128
        print(f"NUMERIC zeta(-1/{ell}) EM K=64: {z64:.12f}; "
              f"K=128: {z128:.12f}; difference: {abs(z64-z128):.3E}")
    for ell, cutoff, N in large_cases:
        F, M, m = exact_case(N, cutoff, 1, ell)
        ratio = numerical_centered(N, cutoff, ell, F)
        print(f"NUMERIC ell={ell} c={cutoff} N={N} M={M} m={m} "
              f"F={F} centered/N^(1-1/ell)={ratio:.9f} "
              f"EM-zeta={zetas[ell]:.9f}")
    print(f"EXACT PASS: {len(large_cases)} large b=1 lattice identities")


if __name__ == "__main__":
    main()
