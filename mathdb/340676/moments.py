"""Exact Laurent expansions for the first two h derivatives of Y_s at h=1."""
from fractions import Fraction as F
from math import comb, factorial
from compute import gamma_polynomials


def add(a, b):
    c = a.copy()
    for k, v in b.items():
        c[k] = c.get(k, 0) + v
    return {k: v for k, v in c.items() if v}


def scale(a, c):
    return {k: c * v for k, v in a.items() if c * v}


def mul(a, b):
    c = {}
    for ka, va in a.items():
        for kb, vb in b.items():
            c[ka + kb] = c.get(ka + kb, 0) + va * vb
    return {k: v for k, v in c.items() if v}


def shift(a, e):
    return {k + e: v for k, v in a.items()}


def ds(a):
    # t = sqrt(1-2s), so dt/ds = -1/t.
    return {k - 2: -k * v for k, v in a.items() if k}


def eval_coeff(a, j):
    """[s^j] sum_k a[k] (1-2s)^(k/2), exactly."""
    result = F(0)
    for k, v in a.items():
        binom = F(1)
        for i in range(j):
            binom *= F(k, 2) - i
            binom /= i + 1
        result += v * binom * (-2)**j
    return result


if __name__ == '__main__':
    t = {1: F(1)}
    Y = {0: F(1), 1: F(-1)}
    A = add(scale(mul(mul(Y, Y), Y), F(1, 3)),
            scale(mul(mul(mul(Y, Y), Y), Y), F(-1, 4)))
    B = add(scale(mul(mul(mul(mul(Y, Y), Y), Y), Y), F(1, 5)),
            scale(mul(mul(mul(mul(mul(Y, Y), Y), Y), Y), Y), F(-1, 6)))
    Y1 = shift(A, -1)
    Y2twice = shift(add(add(mul(Y1, Y1), scale(mul(mul(Y, Y), mul(t, Y1)), 2)),
                        scale(B, -2)), -1)
    first = ds(Y1)
    second = ds(Y2twice)
    print('d_h Y_s =', sorted(first.items()))
    print('d_h^2 Y_s =', sorted(second.items()))
    for j, q in enumerate(gamma_polynomials(12)):
        if not j:
            continue
        q0 = sum(q)
        q1 = sum(i * x for i, x in enumerate(q))
        q2 = sum(i * (i - 1) * x for i, x in enumerate(q))
        assert q0 == factorial(2 * j) // (2**j * factorial(j)), j
        assert eval_coeff(first, j) * factorial(j) == q1, j
        assert eval_coeff(second, j) * factorial(j) == q2, j
        mean_r = F(j, 6) + F(7, 12) - F(3, 4 * (2 * j - 1))
        assert F(q1, q0) == mean_r, j
        assert mean_r == F((j - 1) * (j + 4), 3 * (2 * j - 1)), j
        if j >= 2:
            factorial_moment_2 = (F((2 * j + 1) * (2 * j + 3), 144)
                                  + F(2 * j + 1, 60) - F(3, 8)
                                  - F(17, 12 * (2 * j - 1))
                                  + F(25, 16 * (2 * j - 1) * (2 * j - 3)))
            assert F(q2, q0) == factorial_moment_2, j
            assert factorial_moment_2 == F(
                (j - 2) * (j - 3) * (5 * j * j + 31 * j + 36),
                45 * (2 * j - 1) * (2 * j - 3)), j
            variance_r = F(q2, q0) + mean_r - mean_r * mean_r
            assert variance_r == F(
                22 * j**4 - 44 * j**3 - 199 * j**2 + 521 * j - 156,
                45 * (2 * j - 1)**2 * (2 * j - 3)), j
        P = [sum(4**r * qr * comb(j - 2 * r, a - r)
                 for r, qr in enumerate(q) if 0 <= a - r <= j - 2 * r)
             for a in range(j + 1)]
        total = sum(P)
        variance_x = sum(F((a - F(j, 2))**2 * x, total)
                         for a, x in enumerate(P))
        assert variance_x == F(j, 6) - F(7, 24) + F(3, 8 * (2 * j - 1)), j
        assert variance_x == F(4 * j * j - 9 * j + 8, 12 * (2 * j - 1)), j
        print('moment', j, q0, q1, q2)
