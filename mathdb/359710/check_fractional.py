"""Exact finite checks for three reciprocal-supernorm ensembles.

The rational checks use beta=1, beta=2 and a slowly decreasing rational
sequence. They do not test asymptotic signs. ``--illustrate`` prints a separate
floating-point comparison for beta=1/2; it is not a proof or an assertion.

Run with Python 3.10+::

    python check_fractional.py --max-n 8
    python -O check_fractional.py --max-n 8
    python check_fractional.py --illustrate
"""

from __future__ import annotations

import argparse
import math
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from typing import Iterator


ZERO = Fraction(0)
ONE = Fraction(1)


def require(actual: object, expected: object, label: str) -> None:
    """Keep checks active under ``python -O``."""
    if actual != expected:
        raise AssertionError(f"{label}: got {actual!r}; expected {expected!r}")


def first_primes(count: int) -> list[int]:
    primes: list[int] = []
    candidate = 2
    while len(primes) < count:
        if all(candidate % p for p in primes if p * p <= candidate):
            primes.append(candidate)
        candidate += 1
    return primes


def rational_families(count: int) -> dict[str, list[Fraction]]:
    primes = first_primes(count)
    return {
        "prime-beta-1": [Fraction(1, p) for p in primes],
        "prime-beta-2": [Fraction(1, p * p) for p in primes],
        # q_j = 1/(2+floor(log_2 j)): nonincreasing, rational, tends to zero
        # at logarithmic speed, and q_j is always in (0,1).
        "slow-rational": [Fraction(1, 1 + j.bit_length()) for j in range(1, count + 1)],
    }


def factor(v: Fraction, distinct: bool) -> Fraction:
    return ONE + v if distinct else ONE / (ONE - v)


def product_h(q: list[Fraction], t: Fraction, distinct: bool) -> Fraction:
    value = ONE
    for item in q:
        v = t * item
        if not distinct and v >= ONE:
            raise ValueError("geometric parameter must be below one")
        value *= factor(v, distinct)
    return value


def length_coefficients(q: list[Fraction], degree: int, distinct: bool) -> list[Fraction]:
    """Coefficients of H_k(u) from its finite product."""
    h = [ZERO] * (degree + 1)
    h[0] = ONE
    for value in q:
        degrees = range(degree, 0, -1) if distinct else range(1, degree + 1)
        for r in degrees:
            h[r] += value * h[r - 1]
    return h


def update_t_distribution(
    previous: list[Fraction], v: Fraction, distinct: bool
) -> list[Fraction]:
    """Convolve an independent Bernoulli or geometric count, truncated by degree."""
    result = [ZERO] * len(previous)
    if distinct:
        denominator = ONE + v
        for r in range(len(previous)):
            result[r] = (previous[r] + (v * previous[r - 1] if r else ZERO)) / denominator
    else:
        result[0] = (ONE - v) * previous[0]
        for r in range(1, len(previous)):
            result[r] = (ONE - v) * previous[r] + v * result[r - 1]
    return result


def size_partitions(total: int, minimum: int = 1) -> Iterator[tuple[int, ...]]:
    """All positive partitions of total, in nondecreasing order."""
    if total == 0:
        yield ()
        return
    for first in range(minimum, total + 1):
        for rest in size_partitions(total - first, first):
            yield (first,) + rest


def perimeter_partitions(n: int, maximum: int, distinct: bool) -> Iterator[tuple[int, ...]]:
    """Directly enumerate perimeter n with specified maximum and length."""
    other_count = n - maximum
    if other_count < 0:
        return
    indices = range(1, maximum if distinct else maximum + 1)
    choices = combinations(indices, other_count) if distinct else combinations_with_replacement(indices, other_count)
    for others in choices:
        yield others + (maximum,)


def maximum_partitions_at_length(
    maximum: int, length: int, distinct: bool
) -> Iterator[tuple[int, ...]]:
    """Direct finite-length slice of the maximum ensemble."""
    indices = range(1, maximum if distinct else maximum + 1)
    choices = combinations(indices, length - 1) if distinct else combinations_with_replacement(indices, length - 1)
    for others in choices:
        yield others + (maximum,)


def weight(parts: tuple[int, ...], q: list[Fraction]) -> Fraction:
    result = ONE
    for index in parts:
        result *= q[index - 1]
    return result


def residual_expectation(q: list[Fraction], n: int, distinct: bool) -> Fraction:
    """Enumerate the bounded-support part of the product-law expectation."""
    epsilon = int(distinct)
    end = n - epsilon
    normalizer = product_h(q[:end], ONE, distinct)
    numerator = ZERO
    for total_count in range(n):
        choices = (combinations(range(1, end + 1), total_count) if distinct
                   else combinations_with_replacement(range(1, end + 1), total_count))
        for parts in choices:
            maximum = parts[-1] if parts else 0
            if maximum + total_count <= end:
                numerator += weight(parts, q) * q[n - total_count - 1] / q[n - 1]
    return numerator / normalizer


def tilted_size_distribution(
    q: list[Fraction], n: int, s: Fraction, distinct: bool
) -> dict[tuple[int, int, int], Fraction]:
    """Independent-count DP keyed by (size, length, maximum)."""
    states: dict[tuple[int, int, int], Fraction] = {(0, 0, 0): ONE}
    for index, item in enumerate(q[:n], start=1):
        v = item * s**index
        if not distinct and v >= ONE:
            raise ValueError("geometric tilt must be below one")
        updated: dict[tuple[int, int, int], Fraction] = defaultdict(Fraction)
        p0 = ONE / (ONE + v) if distinct else ONE - v
        for (size, length, maximum), old_mass in states.items():
            copies_limit = min(1 if distinct else n, (n - size) // index)
            probability = p0
            for copies in range(copies_limit + 1):
                new_maximum = index if copies else maximum
                updated[(size + copies * index, length + copies, new_maximum)] += old_mass * probability
                probability *= v
        states = updated
    return dict(states)


def check_exact_case(n: int, q: list[Fraction], distinct: bool, name: str) -> tuple[int, int, int]:
    epsilon = int(distinct)
    direct_perimeter: dict[int, Fraction] = {}
    direct_perimeter_by_length: dict[tuple[int, int], Fraction] = defaultdict(Fraction)
    perimeter_count = 0
    for maximum in range(1, n + 1):
        mass = ZERO
        for parts in perimeter_partitions(n, maximum, distinct):
            part_weight = weight(parts, q)
            mass += part_weight
            direct_perimeter_by_length[(maximum, len(parts))] += part_weight
            perimeter_count += 1
        direct_perimeter[maximum] = mass
    direct_w_p = sum(direct_perimeter.values(), ZERO)

    for maximum in range(1, n + 1):
        degree = n - maximum
        h = length_coefficients(q[:maximum - epsilon], degree, distinct)
        require(direct_perimeter[maximum], q[maximum - 1] * h[degree],
                f"perimeter coefficient {name}, distinct={distinct}, n={n}, k={maximum}")
        require(direct_perimeter_by_length.get((maximum, degree + 1), ZERO),
                direct_perimeter[maximum], f"perimeter length {name}, n={n}, k={maximum}")

    for t in (Fraction(1, 2), ONE, Fraction(3, 2)):
        probability = [ZERO] * (n + 1)
        probability[0] = ONE
        normalizer = ONE
        tilted_terms: list[Fraction] = []
        for maximum in range(1, n + 1):
            if not distinct:
                probability = update_t_distribution(probability, t * q[maximum - 1], distinct)
                normalizer *= factor(t * q[maximum - 1], distinct)
            prefix = q[:maximum - epsilon]
            require(normalizer, product_h(prefix, t, distinct),
                    f"H prefix {name}, distinct={distinct}, n={n}, k={maximum}, t={t}")
            degree = n - maximum
            h = length_coefficients(prefix, degree, distinct)
            require(probability[degree] * normalizer, h[degree] * t**degree,
                    f"independent T law {name}, n={n}, k={maximum}, t={t}")
            term = q[maximum - 1] * normalizer * t**(maximum - n) * probability[degree]
            require(term, direct_perimeter[maximum],
                    f"tilted perimeter term {name}, n={n}, k={maximum}, t={t}")
            tilted_terms.append(term)
            if distinct:
                probability = update_t_distribution(probability, t * q[maximum - 1], distinct)
                normalizer *= factor(t * q[maximum - 1], distinct)
        require(sum(tilted_terms, ZERO), direct_w_p,
                f"tilted perimeter total {name}, distinct={distinct}, n={n}, t={t}")

    maximum_prefix = q[:n - epsilon]
    w_m = q[n - 1] * product_h(maximum_prefix, ONE, distinct)
    require(direct_w_p / w_m, residual_expectation(q, n, distinct),
            f"perimeter/maximum residual identity {name}, distinct={distinct}, n={n}")
    maximum_length_cap = min(6, n + 2)
    for length in range(1, maximum_length_cap + 1):
        direct = sum((weight(parts, q) for parts in maximum_partitions_at_length(n, length, distinct)), ZERO)
        h = length_coefficients(maximum_prefix, length - 1, distinct)
        require(direct, q[n - 1] * h[length - 1],
                f"maximum by length {name}, distinct={distinct}, n={n}, length={length}")
    if distinct:
        finite_total = sum((q[n - 1] * length_coefficients(maximum_prefix, length - 1, True)[length - 1]
                            for length in range(1, n + 1)), ZERO)
        require(finite_total, w_m, f"maximum total {name}, distinct=True, n={n}")

    direct_size: dict[tuple[int, int], Fraction] = defaultdict(Fraction)
    size_count = 0
    for parts in size_partitions(n):
        if distinct and len(parts) != len(set(parts)):
            continue
        direct_size[(len(parts), parts[-1])] += weight(parts, q)
        size_count += 1
    for s in (Fraction(1, 2), Fraction(3, 4)):
        normalizer = ONE
        for index, item in enumerate(q[:n], start=1):
            normalizer *= factor(item * s**index, distinct)
        independent = tilted_size_distribution(q, n, s, distinct)
        require(independent.get((0, 0, 0), ZERO), ONE / normalizer,
                f"tilted empty event {name}, distinct={distinct}, n={n}, s={s}")
        observed_keys = {(length, maximum) for (size, length, maximum), value in independent.items()
                         if size == n and value}
        require(observed_keys, set(direct_size),
                f"size support {name}, distinct={distinct}, n={n}, s={s}")
        for (length, maximum), direct_mass in direct_size.items():
            expected = direct_mass * s**n / normalizer
            require(independent.get((n, length, maximum), ZERO), expected,
                    f"tilted size joint law {name}, distinct={distinct}, n={n}, "
                    f"length={length}, max={maximum}, s={s}")
    return perimeter_count, size_count, maximum_length_cap


def illustrate() -> None:
    """Float-only finite comparison; the exact checks above never use floats."""
    print("\nIllustration only: beta=1/2; finite-n floating-point comparison")
    print("conv n h t sigma Z W_P saddle_ratio")
    for distinct in (False, True):
        for n in (100, 400, 1000):
            q = [1.0 / math.sqrt(p) for p in first_primes(n)]
            epsilon = int(distinct)

            def t_of_index(index: int) -> float:
                item = q[max(index, 1) - 1]
                return 2.0 / (1.0 + math.sqrt(1.0 + 4.0 * item)) if distinct else 1.0 / (1.0 + item)

            def mean_t(end: int, t: float) -> float:
                if distinct:
                    return sum((t * item) / (1.0 + t * item) for item in q[:end])
                return sum((t * item) / (1.0 - t * item) for item in q[:end])

            h = 1
            for candidate in range(1, n + 1):
                end = candidate - epsilon
                if candidate + mean_t(end, t_of_index(end)) <= n:
                    h = candidate
            end = h - epsilon
            lower = t_of_index(end)
            upper = t_of_index(h + 1 - epsilon) if h < n else lower
            target = n - h
            if mean_t(end, upper) < target:
                t = upper
            else:
                lo, hi = lower, upper
                for _ in range(65):
                    mid = (lo + hi) / 2.0
                    if mean_t(end, mid) < target:
                        lo = mid
                    else:
                        hi = mid
                t = (lo + hi) / 2.0

            log_h = [0.0] * (n + 1)
            for j in range(1, n + 1):
                v = t * q[j - 1]
                log_h[j] = log_h[j - 1] + (math.log1p(v) if distinct else -math.log1p(-v))
            sigma2 = sum((t * item) / (1.0 + t * item)**2 if distinct
                         else (t * item) / (1.0 - t * item)**2 for item in q[:end])
            sigma = math.sqrt(sigma2)
            z = 0.0
            for k in range(1, n + 1):
                log_r = (k - h) * math.log(t) + log_h[k - epsilon] - log_h[end]
                gaussian = math.exp(-0.5 * ((k - h) / sigma)**2) / (math.sqrt(2.0 * math.pi) * sigma)
                z += math.exp(log_r) * gaussian

            # Direct finite coefficient recurrence, evaluated independently of
            # the centered Gaussian profile. The k term uses H_{k-epsilon}.
            coeff = [0.0] * (n + 1)
            coeff[0] = 1.0
            w_p = 0.0
            for k in range(1, n + 1):
                item = q[k - 1]
                if not distinct:
                    for degree in range(1, n + 1):
                        coeff[degree] += item * coeff[degree - 1]
                w_p += item * coeff[n - k]
                if distinct:
                    for degree in range(n, 0, -1):
                        coeff[degree] += item * coeff[degree - 1]
            log_approx = (math.log(q[h - 1]) + log_h[end] + (h - n) * math.log(t) + math.log(z))
            approx = math.exp(log_approx)
            print(f"{'D' if distinct else 'U':>4} {n:4d} {h:4d} {t:.6f} "
                  f"{sigma:.3f} {z:.6f} {w_p:.6g} {w_p / approx:.6f}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=8,
                        help="run exact checks for all 1 <= n <= max-n (default 8)")
    parser.add_argument("--illustrate", action="store_true",
                        help="add a float-only finite-n perimeter saddle table")
    args = parser.parse_args()
    if args.max_n < 1:
        parser.error("--max-n must be positive")
    cases = perimeter_count = size_count = maximum_slices = 0
    for name, q in rational_families(args.max_n).items():
        for distinct in (False, True):
            for n in range(1, args.max_n + 1):
                p, s, slices = check_exact_case(n, q, distinct, name)
                cases += 1
                perimeter_count += p
                size_count += s
                maximum_slices += slices
    print(f"Exact OK: {cases} cases; {perimeter_count} perimeter partitions; "
          f"{size_count} size partitions; {maximum_slices} maximum-length slices; "
          "3 rational families, both multiplicity conventions.")
    if args.illustrate:
        illustrate()


if __name__ == "__main__":
    main()
