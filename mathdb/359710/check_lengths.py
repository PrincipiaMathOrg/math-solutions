"""Exact finite checks for Lengths.tex, Sections 1, 3, 4, and 6.

Run with ``python check_lengths.py --max-n 10`` (also works with ``-O``).
All weights, coefficients, probabilities, and comparisons use Fraction. The
default bound keeps exhaustive partition and residual-vector enumeration fast;
larger bounds can be requested at the command line.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement
from typing import Iterator


ZERO = Fraction(0)
ONE = Fraction(1)


def check(actual: object, expected: object, label: str) -> None:
    """Raise even when Python assertions are disabled by -O."""
    if actual != expected:
        raise AssertionError(f"{label}: got {actual!r}, expected {expected!r}")


def first_primes(count: int) -> list[int]:
    primes: list[int] = []
    candidate = 2
    while len(primes) < count:
        if all(candidate % p for p in primes if p * p <= candidate):
            primes.append(candidate)
        candidate += 1
    return primes


def size_partitions(total: int, length: int, minimum: int = 1) -> Iterator[tuple[int, ...]]:
    """Enumerate partitions as nondecreasing tuples, exactly once."""
    if length == 0:
        if total == 0:
            yield ()
        return
    for first in range(minimum, total // length + 1):
        for rest in size_partitions(total - first, length - 1, first):
            yield (first,) + rest


def perimeter_partitions(n: int, length: int) -> Iterator[tuple[int, ...]]:
    """Enumerate independently of size_partitions, using largest=n-length+1."""
    largest = n - length + 1
    if largest < 1 or length < 1:
        return
    for lower in combinations_with_replacement(range(1, largest + 1), length - 1):
        yield lower + (largest,)


def original_weight(parts: tuple[int, ...], primes: list[int]) -> Fraction:
    weight = ONE
    for part in parts:
        weight /= primes[part - 1]
    return weight


def residual(parts: tuple[int, ...], m: int) -> tuple[int, ...]:
    shifted = [part - 1 for part in parts if part > 1]
    if not shifted:
        raise AssertionError("m>0 must leave a nonempty shifted partition")
    shifted.remove(max(shifted))  # Remove one largest copy, without a tie factor.
    counts = [0] * m
    for part in shifted:
        counts[part - 1] += 1
    return tuple(counts)


def grouped_enumeration(
    partitions: Iterator[tuple[int, ...]], m: int, primes: list[int]
) -> tuple[Fraction, dict[tuple[int, ...], Fraction], int]:
    mass = ZERO
    by_residual: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
    count = 0
    for parts in partitions:
        weight = original_weight(parts, primes)
        mass += weight
        count += 1
        if m > 0:
            by_residual[residual(parts, m)] += weight
    return mass, dict(by_residual), count


def residual_vectors(m: int, r: int) -> Iterator[tuple[int, ...]]:
    for length in range(r + 1):
        for parts in combinations_with_replacement(range(1, m + 1), length):
            counts = [0] * m
            for part in parts:
                counts[part - 1] += 1
            yield tuple(counts)


def vector_weight(y: tuple[int, ...], q: list[Fraction]) -> Fraction:
    result = ONE
    for count, value in zip(y, q):
        result *= value**count
    return result


def h_product(q: list[Fraction], degree: int) -> list[Fraction]:
    """Coefficients of H(u)=product_j (1-u q_j)^(-1)."""
    h = [ZERO] * (degree + 1)
    h[0] = ONE
    for value in q:
        for k in range(1, degree + 1):
            h[k] += value * h[k - 1]
    return h


def cumulative(h: list[Fraction]) -> list[Fraction]:
    result: list[Fraction] = []
    total = ZERO
    for value in h:
        total += value
        result.append(total)
    return result


def b_product(q: list[Fraction], m: int) -> list[Fraction]:
    """Build B from [z^m] product_i (1-u q_i z^i)^(-1)/(u q_m)."""
    coefficient = [[ZERO] * (m + 1) for _ in range(m + 1)]
    coefficient[0][0] = ONE
    for index, value in enumerate(q, start=1):
        for size in range(index, m + 1):
            for length in range(1, m + 1):
                coefficient[size][length] += value * coefficient[size - index][length - 1]
    return [coefficient[m][length + 1] / q[m - 1] for length in range(m)]


def b_enumeration(q: list[Fraction], m: int) -> list[Fraction]:
    """Independently enumerate every shifted partition rho of size m."""
    result = [ZERO] * m
    for length in range(1, m + 1):
        for rho in size_partitions(m, length):
            weight = ONE
            for part in rho:
                weight *= q[part - 1]
            result[length - 1] += weight / q[m - 1]
    return result


def pattern_vectors(m: int, r: int) -> set[tuple[int, ...]]:
    """Zero, singles, repetitions and mixed compulsory-copy events."""
    patterns: set[tuple[int, ...]] = {(0,) * m}
    for index in range(m):
        unit = [0] * m
        unit[index] = 1
        patterns.add(tuple(unit))
    for index in {0, m - 1}:
        twice = [0] * m
        twice[index] = 2
        patterns.add(tuple(twice))
    if m >= 2:
        mixed = [0] * m
        mixed[0] = 1
        mixed[-1] = 1
        patterns.add(tuple(mixed))
        mixed[0] = 2
        patterns.add(tuple(mixed))
    if r >= 1:
        long_pattern = [0] * m
        long_pattern[0] = r
        patterns.add(tuple(long_pattern))
    return patterns


def pole_check(q: list[Fraction], h: list[Fraction], max_k: int) -> int:
    """Section 6 identity via a separate geometric-count convolution."""
    a = Fraction(3, 2)
    h_star_at_a = ONE
    distribution = [ZERO] * (max_k + 1)
    distribution[0] = ONE
    for value in q[1:]:  # The missing p=3 factor is q_1=2/3.
        parameter = a * value
        if not ZERO <= parameter < ONE:
            raise AssertionError(f"invalid geometric parameter {parameter}")
        h_star_at_a /= ONE - parameter
        updated = [ZERO] * (max_k + 1)
        for old_total, old_mass in enumerate(distribution):
            if old_mass == ZERO:
                continue
            geometric_mass = ONE - parameter
            for copies in range(max_k - old_total + 1):
                updated[old_total + copies] += old_mass * geometric_mass
                geometric_mass *= parameter
        distribution = updated
    cdf = cumulative(distribution)
    for k in range(max_k + 1):
        check(h[k], a ** (-k) * h_star_at_a * cdf[k], f"pole m={len(q)}, k={k}")
    return max_k + 1


def check_pair(n: int, length: int, primes: list[int]) -> tuple[int, int, int, int]:
    m = n - length
    r = length - 1
    size_mass, size_by_y, size_count = grouped_enumeration(
        size_partitions(n, length), m, primes
    )
    perimeter_mass, perimeter_by_y, perimeter_count = grouped_enumeration(
        perimeter_partitions(n, length), m, primes
    )
    if m == 0:
        expected = Fraction(1, 2**n)
        check(size_mass, expected, f"all ones size n={n}")
        check(perimeter_mass, expected, f"all ones perimeter n={n}")
        check((size_count, perimeter_count), (1, 1), f"all ones count n={n}")
        return size_count, perimeter_count, 0, 0

    q = [Fraction(2, primes[j]) for j in range(1, m + 1)]
    pole_degree = max(12, 2 * r)
    h = h_product(q, max(r, pole_degree))
    c = cumulative(h)
    b = b_product(q, m)
    check(b, b_enumeration(q, m), f"B coefficients m={m}")
    check(perimeter_mass, Fraction(1, 2**length) * q[-1] * c[r],
          f"A_P n={n}, length={length}")
    check(size_mass, Fraction(1, 2**length) * q[-1] * sum(b[:r + 1], ZERO),
          f"A_S n={n}, length={length}")

    predicted_size: dict[tuple[int, ...], Fraction] = {}
    predicted_perimeter: dict[tuple[int, ...], Fraction] = {}
    h_from_vectors = [ZERO] * (r + 1)
    vectors = list(residual_vectors(m, r))
    for y in vectors:
        j_count = sum(y)
        residual_size = sum((j + 1) * copies for j, copies in enumerate(y))
        maximum = max((j + 1 for j, copies in enumerate(y) if copies), default=0)
        weight = vector_weight(y, q)
        h_from_vectors[j_count] += weight
        base = Fraction(1, 2**length) * q[-1] * weight
        predicted_perimeter[y] = base
        if residual_size + maximum <= m:
            predicted_size[y] = base * q[m - residual_size - 1] / q[-1]
        else:
            predicted_size[y] = ZERO
    check(h_from_vectors, h[:r + 1], f"H coefficients m={m}, r={r}")
    check(set(size_by_y).union(perimeter_by_y).difference(predicted_perimeter),
          set(), f"unexpected residual support n={n}, length={length}")
    for y in vectors:
        check(perimeter_by_y.get(y, ZERO), predicted_perimeter[y],
              f"perimeter residual n={n}, length={length}, y={y}")
        check(size_by_y.get(y, ZERO), predicted_size[y],
              f"size residual/D n={n}, length={length}, y={y}")
    check(sum(predicted_size.values(), ZERO), size_mass, f"size residual total n={n}")
    check(sum(predicted_perimeter.values(), ZERO), perimeter_mass,
          f"perimeter residual total n={n}")

    event_count = 0
    for pattern in pattern_vectors(m, r):
        d = sum(pattern)
        observed = sum(
            (weight for y, weight in perimeter_by_y.items()
             if all(yj >= aj for yj, aj in zip(y, pattern))), ZERO
        ) / perimeter_mass
        expected = (c[r - d] / c[r] if d <= r else ZERO) * vector_weight(pattern, q)
        check(observed, expected,
              f"compulsory pattern n={n}, length={length}, a={pattern}")
        event_count += 1

    pole_count = pole_check(q, h, pole_degree)
    return size_count, perimeter_count, len(vectors), event_count + pole_count


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=10,
                        help="exhaustively check every 1 <= n <= max-n (default: 10)")
    args = parser.parse_args()
    if args.max_n < 1:
        parser.error("--max-n must be positive")
    primes = first_primes(args.max_n)
    pairs = size_parts = perimeter_parts = residuals = extra_checks = 0
    for n in range(1, args.max_n + 1):
        for length in range(1, n + 1):
            s, p, y, extra = check_pair(n, length, primes)
            pairs += 1
            size_parts += s
            perimeter_parts += p
            residuals += y
            extra_checks += extra
    print(f"OK: n=1..{args.max_n}; {pairs} (n,length) pairs; "
          f"{size_parts} size partitions; {perimeter_parts} perimeter partitions; "
          f"{residuals} residual vectors; {extra_checks} event/pole identities.")


if __name__ == "__main__":
    main()
