"""Independent exact small-depth tests of the cylinder decomposition."""
from fractions import Fraction as F
from math import gcd
from check_survey import S, log_nat, check


def cut(n):
    lo, hi = log_nat(n)
    check(n*lo//S == n*hi//S)
    return n*lo//S


def centers(n, h):
    yield F(0), F(0), F(1, h+1)
    for q in range(2, n+1):
        b = q*(h//q+1)
        for p in range(1, q):
            if gcd(p, q) != 1:
                continue
            x, r = F(p, q), pow(p, -1, q)
            yield x-F(1, q*(b+r)), x, x+F(1, q*(b+q-r))
    yield 1-F(1, h+2), F(1), F(1)


def sample(x, n, h):
    # x is strictly inside a cell and has no reduced denominator <= n.
    check(x.denominator > n)
    a, b = x.denominator, x.numerator
    r, q, best = 0, 1, 0
    while q <= n:
        check(b > 0)
        k, rem = divmod(a, b)
        best = max(best, k*q)
        r, q = q, k*q+r
        a, b = b, rem
    check(2*best > n)
    return best > h


def main():
    centers_seen = cells = 0
    for n in range(3, 61):
        h = cut(n)
        last = F(0)
        for left, center, right in sorted(centers(n, h)):
            check(last <= left <= center <= right <= 1)
            for a, b, expected in [(last, left, False), (left, center, True),
                                   (center, right, True)]:
                if a < b:
                    check(sample((a+b)/2, n, h) == expected)
                    cells += 1
            last = right
            centers_seen += 1
        check(last == 1)
    print(f"Depths 3 through 60: {centers_seen} centers and {cells} cell tests passed.")


if __name__ == '__main__':
    main()
