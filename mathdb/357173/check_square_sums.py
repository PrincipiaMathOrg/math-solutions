"""Exact floor sums and class numbers. Python 3.10+, standard library only.

The class numbers are computed independently by enumerating primitive
reduced positive definite binary quadratic forms. All checks are finite.
"""
from __future__ import annotations

from argparse import ArgumentParser
from fractions import Fraction as F
from math import gcd, isqrt


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def six_class_sums(bound: int) -> list[int]:
    """Six times the weighted class-number divisor sum for every modulus."""
    h = [0] * (bound + 1)
    for a in range(1, isqrt(bound // 3) + 1):
        for b in range(-a + 1, a + 1):
            for c in range(a + (b < 0), (bound + b*b) // (4*a) + 1):
                d = 4*a*c - b*b
                if gcd(a, b, c) == 1:
                    h[d] += 2 if d == 3 else (3 if d == 4 else 6)
    totals = [0] * (bound + 1)
    for d in range(3, bound + 1):
        if h[d]:
            for n in range(d, bound + 1, d):
                totals[n] += h[d]
    return totals


def square_parts(bound: int) -> list[int]:
    parts = [1] * (bound + 1)
    for d in range(2, isqrt(bound) + 1):
        for k in range(d*d, bound + 1, d*d):
            parts[k] = d
    return parts


def check_cd(n: int, root: int, six_h: int) -> None:
    r = n % 4
    floors = sum(isqrt(n*j) for j in range(1, n//4 + 1))
    residues = sum(k*k % n for k in range(n))
    check(6*residues == 3*n*(n-root)-n*six_h, ("complete residues", n))
    # The expression below is 24 times the centered floor sum.
    lhs = 24*floors - 2*(n*n-1)
    rhs = (3*(n-1)*(1-r)+6*(root-1)-3*(n % 2 == 0)
           + 12*(r == 0)-2*six_h)
    check(lhs == rhs, ("quarter sum", n))


def check_garcia(n: int, d: int, six_h: int) -> None:
    p = 4*n-1
    m = n*n//p
    r = n % 4
    b = sum(isqrt(k*p) for k in range(1, m+1))
    t = sum((1+isqrt(4*k*p+3*p-4))//2 for k in range(m))
    a = b+t
    exact = sum(j*j % p for j in range(p))
    endpoint = sum(j*j % p == 0 for j in range(1, n))
    check(m == n//4 and endpoint == d//4, ("endpoints", n))
    check(6*p*(a+m)+p*n*(n+1) == 12*n*p*m+6*p*endpoint+3*exact,
          ("unfolded sum", n))
    delta = int(d % 4 == 3)
    check(4*(m*p+2*n)-12*a == 2*r*(n-1)+6*(1+delta)+six_h,
          ("class-number correction", n))
    jumps = sum((k-1)**2 % p + (k+1-3*n) % p >= p
                for k in range(2, n+3))
    check(jumps == 1+m+b-t-endpoint, ("paired jump", n))
    corr = 0
    for k in range(1, 2*n):
        s = k*k % p
        if s:
            corr += (1 if k < n else -1)*(2*s-p)
    check(8*p*jumps == 3*n*p-n+4*p*(1+delta)+4*corr,
          ("signed quarter correlation", n))


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bound", type=int, default=12000)
    bound = parser.parse_args().bound
    if bound < 15:
        parser.error("--bound must be at least 15")
    sums = six_class_sums(bound)
    parts = square_parts(bound)
    for n in range(1, bound+1):
        check_cd(n, parts[n], sums[n])
    print(f"Complete residues and quarter floor sums for 1..{bound} verified")
    for n in range(4, (bound+1)//4 + 1):
        p = 4*n-1
        check_garcia(n, parts[p], sums[p])
    print(f"Paired floors, endpoints, jumps and correlations for n=4..{(bound+1)//4} verified")
    s15 = F(sum(k*k % 15 for k in range(15)), 15)
    check(s15 == F(14, 3), "sign in (7.1)")
    print("S_15 =", s15, "where (7.1) with the printed minus gives", F(26, 3))
    print("All finite checks passed")


if __name__ == "__main__":
    main()
