"""Exact finite checks and a separate numerical illustration for Variation.tex.

The exact section uses Fraction throughout. It checks every observed subset of
{1,...,n} for n up to --max-n, including the empty and full subsets. The
--illustrate section uses floating point only to display finite-n values; it
does not assert convergence or use floats in an exact check.

Python 3.10+ and the standard library suffice. Checks remain active under -O.
"""

from __future__ import annotations

import argparse
import math
from collections import defaultdict
from fractions import Fraction
from itertools import combinations


ZERO = Fraction(0)
ONE = Fraction(1)


def require(actual: object, expected: object, label: str) -> None:
    if actual != expected:
        raise AssertionError(f"{label}: got {actual!r}, expected {expected!r}")


def rational_weights(n: int, family: str) -> list[Fraction]:
    if family == "uniform":
        return [ONE] * n
    if family == "decreasing":
        return [Fraction(1, j + 1) for j in range(1, n + 1)]
    raise ValueError(f"unknown weight family {family}")


def factor(v: Fraction, bound: int | None) -> Fraction:
    if bound is None:
        return ONE / (ONE - v)
    return sum((v**count for count in range(bound + 1)), ZERO)


def normalizer(indices: tuple[int, ...], v: list[Fraction], bound: int | None) -> Fraction:
    result = ONE
    for j in indices:
        result *= factor(v[j - 1], bound)
    return result


def size_distribution(
    indices: tuple[int, ...], v: list[Fraction], bound: int | None, target: int
) -> list[Fraction]:
    """Independent-product distribution, truncated at size target."""
    distribution = [ZERO] * (target + 1)
    distribution[0] = ONE
    for j in indices:
        parameter = v[j - 1]
        denominator = factor(parameter, bound)
        limit = target // j if bound is None else min(bound, target // j)
        new_distribution = [ZERO] * (target + 1)
        powers = [ONE]
        for _ in range(limit):
            powers.append(powers[-1] * parameter)
        for previous_size, probability in enumerate(distribution):
            if probability == ZERO:
                continue
            for count in range(min(limit, (target - previous_size) // j) + 1):
                new_distribution[previous_size + j * count] += probability * powers[count] / denominator
        distribution = new_distribution
    return distribution


def fixed_size_vectors(n: int, bound: int | None) -> list[tuple[int, ...]]:
    """Enumerate the finite support of S=n, including restricted counts."""
    result: list[tuple[int, ...]] = []

    def visit(j: int, remaining: int, prefix: tuple[int, ...]) -> None:
        if j > n:
            if remaining == 0:
                result.append(prefix)
            return
        limit = remaining // j if bound is None else min(bound, remaining // j)
        for count in range(limit + 1):
            visit(j + 1, remaining - j * count, prefix + (count,))

    visit(1, n, ())
    return result


def observed_vectors(
    indices: tuple[int, ...], n: int, bound: int | None
) -> list[tuple[tuple[int, ...], int]]:
    """All vectors on I whose observed size does not exceed n."""
    result: list[tuple[tuple[int, ...], int]] = []

    def visit(position: int, size: int, prefix: tuple[int, ...]) -> None:
        if position == len(indices):
            result.append((prefix, size))
            return
        j = indices[position]
        limit = (n - size) // j if bound is None else min(bound, (n - size) // j)
        for count in range(limit + 1):
            visit(position + 1, size + j * count, prefix + (count,))

    visit(0, 0, ())
    return result


def unconditioned_vector_mass(
    observed: tuple[int, ...], indices: tuple[int, ...],
    v: list[Fraction], bound: int | None
) -> Fraction:
    numerator = ONE
    for j, count in zip(indices, observed):
        numerator *= v[j - 1] ** count
    return numerator / normalizer(indices, v, bound)


def exact_case(n: int, bound: int | None, family: str, x: Fraction) -> tuple[int, int]:
    indices = tuple(range(1, n + 1))
    q = rational_weights(n, family)
    v = [q[j - 1] * x**j for j in indices]
    full_vectors = fixed_size_vectors(n, bound)
    full_normalizer = normalizer(indices, v, bound)
    direct_full: dict[tuple[int, ...], Fraction] = {}
    for counts in full_vectors:
        numerator = ONE
        for item, count in zip(v, counts):
            numerator *= item**count
        direct_full[counts] = numerator / full_normalizer
    p_full = size_distribution(indices, v, bound, n)[n]
    require(sum(direct_full.values(), ZERO), p_full,
            f"direct full size n={n}, b={bound}, q={family}, x={x}")
    if p_full == ZERO:
        raise AssertionError("conditioning event unexpectedly has zero probability")

    subset_count = 0
    for mask in range(1 << n):
        observed_indices = tuple(j for j in indices if mask & (1 << (j - 1)))
        other_indices = tuple(j for j in indices if not mask & (1 << (j - 1)))
        p_i = size_distribution(observed_indices, v, bound, n)
        p_j = size_distribution(other_indices, v, bound, n)
        direct_conditional: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
        for counts, mass in direct_full.items():
            key = tuple(counts[j - 1] for j in observed_indices)
            direct_conditional[key] += mass / p_full

        observed = observed_vectors(observed_indices, n, bound)
        vector_overlap = ZERO
        vector_density_absolute = ZERO
        size_conditional = [ZERO] * (n + 1)
        for observed_counts, k in observed:
            product_mass = unconditioned_vector_mass(observed_counts, observed_indices, v, bound)
            density = p_j[n - k] / p_full
            conditional_mass = product_mass * density
            require(conditional_mass, direct_conditional.get(observed_counts, ZERO),
                    f"vector density n={n}, b={bound}, q={family}, x={x}, I={observed_indices}, y={observed_counts}")
            vector_overlap += min(product_mass, conditional_mass)
            vector_density_absolute += product_mass * abs(density - ONE)
            size_conditional[k] += conditional_mass
        require(set(direct_conditional).difference(y for y, _ in observed), set(),
                f"conditional support n={n}, I={observed_indices}")
        require(sum(size_conditional, ZERO), ONE,
                f"conditional normalization n={n}, I={observed_indices}")
        for k in range(n + 1):
            require(size_conditional[k], p_i[k] * p_j[n - k] / p_full,
                    f"size density n={n}, b={bound}, q={family}, x={x}, I={observed_indices}, k={k}")

        tail_i = ONE - sum(p_i, ZERO)
        tv_vector_overlap = ONE - vector_overlap
        tv_vector_density = (vector_density_absolute + tail_i) / 2
        tv_size_overlap = ONE - sum((min(size_conditional[k], p_i[k]) for k in range(n + 1)), ZERO)
        tv_size_density = (sum((p_i[k] * abs(p_j[n - k] / p_full - ONE)
                                for k in range(n + 1)), ZERO) + tail_i) / 2
        require(tv_vector_overlap, tv_vector_density,
                f"TV vector identity n={n}, b={bound}, q={family}, x={x}, I={observed_indices}")
        require(tv_size_overlap, tv_size_density,
                f"TV size identity n={n}, b={bound}, q={family}, x={x}, I={observed_indices}")
        require(tv_vector_overlap, tv_size_overlap,
                f"TV vector=size n={n}, b={bound}, q={family}, x={x}, I={observed_indices}")
        subset_count += 1
    return subset_count, len(full_vectors)


def partition_numbers(limit: int) -> list[int]:
    """Euler's generalized-pentagonal recurrence, with exact integers."""
    p = [0] * (limit + 1)
    p[0] = 1
    for n in range(1, limit + 1):
        total = 0
        k = 1
        while k * (3 * k - 1) // 2 <= n:
            sign = 1 if k % 2 else -1
            g_minus = k * (3 * k - 1) // 2
            g_plus = k * (3 * k + 1) // 2
            total += sign * p[n - g_minus]
            if g_plus <= n:
                total += sign * p[n - g_plus]
            k += 1
        p[n] = total
    return p


def restricted_partitions_multiples(n: int, d: int, p: list[int]) -> tuple[list[int], list[int]]:
    """J=dZ: p_J(k)=p(k/d); P_I(z)=P(z) product_r(1-z^(dr))."""
    p_j = [p[k // d] if k % d == 0 else 0 for k in range(n + 1)]
    p_i = [0] * (n + 1)
    pentagonal: list[tuple[int, int]] = [(0, 1)]
    r = 1
    while d * r * (3 * r - 1) // 2 <= n:
        sign = -1 if r % 2 else 1
        pentagonal.append((d * r * (3 * r - 1) // 2, sign))
        plus = d * r * (3 * r + 1) // 2
        if plus <= n:
            pentagonal.append((plus, sign))
        r += 1
    for k in range(n + 1):
        p_i[k] = sum(sign * p[k - shift] for shift, sign in pentagonal if shift <= k)
    return p_i, p_j


def restricted_partitions_initial_block(n: int, m: int, p: list[int]) -> tuple[list[int], list[int]]:
    """J={1,...,m}: separate product DP and Euler-factor cancellation."""
    p_j = [0] * (n + 1)
    p_j[0] = 1
    for j in range(1, m + 1):
        for k in range(j, n + 1):
            p_j[k] += p_j[k - j]
    p_i = p.copy()
    for j in range(1, m + 1):
        for k in range(n, j - 1, -1):
            p_i[k] -= p_i[k - j]
    return p_i, p_j


def mean_size(n_scale: float) -> float:
    cutoff = max(100, math.ceil(60.0 * n_scale))
    return sum(j / math.expm1(j / n_scale) for j in range(1, cutoff + 1))


def saddle_scale(n: int) -> float:
    lo = 0.01
    hi = max(1.0, math.sqrt(float(n)))
    while mean_size(hi) < n:
        hi *= 2.0
    for _ in range(70):
        mid = (lo + hi) / 2.0
        if mean_size(mid) < n:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2.0


def theoretical_f(rho: float, d: int) -> float:
    c = math.sqrt(2.0 * (1.0 - rho) / rho * math.log(d / math.sqrt(1.0 - rho)))
    return math.erf(c / math.sqrt(2.0 * (1.0 - rho))) - math.erf(c / math.sqrt(2.0)) / d


def log_partition_product(indices: range, n_scale: float) -> float:
    return -sum(math.log(-math.expm1(-j / n_scale)) for j in indices)


def numerical_delta(
    n: int, n_scale: float, p: list[int], p_i: list[int], p_j: list[int],
    log_z_i: float
) -> tuple[float, float]:
    log_pn = math.log(p[n])
    overlap = 0.0
    conditional_sum = 0.0
    for k in range(n + 1):
        if p_i[k] == 0:
            continue
        product_mass = math.exp(math.log(p_i[k]) - k / n_scale - log_z_i)
        if p_j[n - k] == 0:
            continue
        conditional_mass = math.exp(math.log(p_i[k]) + math.log(p_j[n - k]) - log_pn)
        overlap += min(product_mass, conditional_mass)
        conditional_sum += conditional_mass
    return 1.0 - overlap, conditional_sum


def illustrate() -> None:
    print("\nIllustration only: uniform unrestricted partitions; finite-n floats, no convergence claim")
    print(f"Theory F1(1/2)={theoretical_f(0.5, 1):.6f}; "
          f"F2(1/2)={theoretical_f(0.5, 2):.6f}; "
          f"F3(2/3)={theoretical_f(2.0 / 3.0, 3):.6f}")
    print("n set N rho_J Delta_n conditional_mass")
    for n in (100, 1000, 5000):
        p = partition_numbers(n)
        n_scale = saddle_scale(n)
        cutoff = max(n, math.ceil(60.0 * n_scale))
        variance_terms = [0.0] * (cutoff + 1)
        for j in range(1, cutoff + 1):
            v = math.exp(-j / n_scale)
            variance_terms[j] = j * j * v / (1.0 - v)**2
        variance_total = sum(variance_terms)
        log_z_total = log_partition_product(range(1, cutoff + 1), n_scale)
        half = variance_total / 2.0
        running = 0.0
        m = 0
        while running < half and m < cutoff:
            m += 1
            running += variance_terms[m]
        if m > 0 and abs(running - variance_terms[m] - half) < abs(running - half):
            m -= 1
            running -= variance_terms[m + 1]
        cases = (("even", 2), ("triple", 3), (f"block-1..{m}", 0))
        for label, d in cases:
            if d:
                p_i, p_j = restricted_partitions_multiples(n, d, p)
                j_indices = range(d, cutoff + 1, d)
            else:
                p_i, p_j = restricted_partitions_initial_block(n, m, p)
                j_indices = range(1, m + 1)
            # This is an exact integer check of the coefficient construction,
            # separate from the floating-point comparison below.
            require(sum(p_i[k] * p_j[n - k] for k in range(n + 1)), p[n],
                    f"Euler coefficient convolution n={n}, set={label}")
            if any(value < 0 for value in p_i):
                raise AssertionError(f"negative restricted coefficient n={n}, set={label}")
            variance_j = sum(variance_terms[j] for j in j_indices)
            log_z_j = log_partition_product(j_indices, n_scale)
            delta, conditional_sum = numerical_delta(n, n_scale, p, p_i, p_j,
                                                       log_z_total - log_z_j)
            print(f"{n:4d} {label:>12s} {n_scale:8.4f} "
                  f"{variance_j / variance_total:.6f} {delta:.6f} {conditional_sum:.8f}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=7,
                        help="exact checks for all targets 1..max-n (default 7)")
    parser.add_argument("--illustrate", action="store_true",
                        help="print a separate floating-point finite-n table")
    args = parser.parse_args()
    if args.max_n < 1:
        parser.error("--max-n must be positive")
    cases = subsets = full_vectors = 0
    for n in range(1, args.max_n + 1):
        for bound in (1, 2, None):
            for family in ("uniform", "decreasing"):
                for x in (Fraction(1, 2), Fraction(2, 3)):
                    count, vectors = exact_case(n, bound, family, x)
                    cases += 1
                    subsets += count
                    full_vectors += vectors
    print(f"Exact OK: {cases} models; {subsets} observed subsets; "
          f"{full_vectors} fixed-size full vectors checked.")
    if args.illustrate:
        illustrate()


if __name__ == "__main__":
    main()
