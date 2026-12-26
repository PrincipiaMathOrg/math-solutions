"""Exact finite checks for MathDB 330197 and 330198, using Python 3.11+.

The finite identities are checked both sides independently. The analytic
statements in Beatty.tex have written proofs and do not rely on these tests.
"""
from fractions import Fraction as F
from functools import cache
from math import ceil, floor, gcd


def require(ok, *context):
    if not ok:
        raise ArithmeticError(context)


@cache
def H(n):
    return sum((F(1, j) for j in range(1, n + 1)), F(0))


@cache
def A(r, u):
    return sum((F(1, u + j) for j in range(r)), F(0)) / r


def fractional(x):
    return x - floor(x)


def finite_identity(x, n, r):
    m = floor((n + 1) / x)
    lhs = x * sum((fractional((j + 1) / x) / (j * (j + r))
                   for j in range(1, n + 1)), F(0))
    r_sum = sum((x * A(r, ceil(j*x) - 1) - F(1, j)
                 for j in range(1, m + 1)), F(0))
    rhs = (H(n) / r + F(r - 1, r) * (H(n+r) - H(r))
           - H(m) - r_sum + x * m * A(r, n+1))
    require(lhs == rhs, "summation", x, n, r, lhs, rhs)
    return (n + 1) / x == m


def jump_check(p, q, m):
    x = F(p, q)
    step = F(1, 2*q*m)
    left = right = F(0)
    for i in range(1, m + 1):
        lm = ceil(i * (x-step)) - 1
        rm = ceil(i * (x+step)) - 1
        require(lm == ceil(i*x)-1 and rm == floor(i*x), "sides", x, i)
        left += x / lm - F(1, i)
        right += x / rm - F(1, i)
        require(0 < x/lm - F(1, i) <= F(1, i*i), "tail bound", x, i)
    expected = sum((F(1, q*j*(p*j - 1)) for j in range(1, m//q + 1)), F(0))
    require(left - right == expected, "jump", x, m)


def certificate():
    # sqrt(2) < 2 gives 99/50 < a < 2, then 2 < b < 99/49.
    a_low, b_high = F(99, 50), F(99, 49)
    require(a_low / (a_low - 1) == b_high, "complement")
    for m in range(1, 6):
        require(2*m-1 < m*a_low and m*b_high < 2*m+1, "floor window", m)
    bound = sum((a_low / (2*m-1) - b_high / (2*m)
                 for m in range(1, 6)), F(0)) - F(1, 5)
    require(bound == F(50579, 49000) and bound > 1, "certificate", bound)
    return bound


def main():
    cases = boundary = jumps = 0
    for q in range(1, 9):
        for p in range(q + 1, 5*q + 1):
            if gcd(p, q) != 1:
                continue
            x = F(p, q)
            for n in (1, 2, 3, 4, 5, 7, 10, 13, 20, 29, 50):
                for r in (1, 2, 3, 5, 9):
                    boundary += finite_identity(x, n, r)
                    cases += 1
            for m in (1, 3, 10, 32, 65):
                jump_check(p, q, m)
                jumps += 1
    for m in range(1, 101):
        require(sum((F(1, i*(2*i-1)) for i in range(1, m+1)), F(0))
                == 2*(H(2*m)-H(m)), "extremal sum", m)
    print(f"Finite identities: {cases} (including {boundary} endpoint equalities)")
    print(f"Truncated jumps: {jumps}")
    print("Extremal partial sums: 100")
    print(f"Strict lower bound on the complementary example: {certificate()} > 1")
    print("All exact finite checks passed.")


if __name__ == "__main__":
    main()
