"""Exact tests for Rounding two moving square roots. Python 3.10+, no dependencies."""
from fractions import Fraction as F
from math import gcd, isqrt, lcm
from collections import Counter


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def shifted(s, z):
    """Floor of a rational shift plus the square root of a nonnegative rational."""
    a, d = s.numerator, s.denominator
    k = (a + isqrt(d*d*z.numerator//z.denominator))//d
    check((k <= s or (k-s)**2 <= z) and k+1 > s and (k+1-s)**2 > z, (s, z, k))
    return k


def crossing(p, m, s, b):
    direct = sum(shifted(s, j*p+b) for j in range(m))
    lo, hi = shifted(s, b), shifted(s, m*p+b)
    integral, correction, ties = F(m*lo), F(0), 0
    for j in range(lo+1, hi+1):
        t = ((j-s)**2-b)/p
        check(0 < t <= m, (p, m, b, t))
        integral += m-t
        correction += (-t) % 1
        ties += t.denominator == 1
    check(integral-correction == direct, (p, m, s, b))
    return direct, ties


def sums(bound):
    shifts = [(F(0), F(0), F(0)), (F(1, 2), F(3, 4), F(-1)),
              (F(-7, 3), F(0), F(5, 7)), (F(9, 4), F(5, 3), F(4, 9))]
    count = ties = 0
    for n in range(1, bound+1):
        for c, offset in [(F(4), F(-1)), (F(1), F(0)), (F(2, 3), F(1, 5)),
                          (F(7, 3), F(-1, 2)), (F(5, 2), F(3, 7))]:
            p = c*n+offset
            m = n*n//p
            rho, d = n*n/p-m, m*p+2*n
            check(d == n*n+2*n-p*rho, (n, p))
            check(n*n/p == 2*n/c-p/c**2+(p-c*n)**2/(c**2*p), (n, p, c))
            first, t = crossing(p, m, F(0), p)
            ties += t
            for alpha, beta, gamma in shifts:
                b = beta*p+gamma
                if b < 0:
                    continue
                second, t = crossing(p, m, alpha, b)
                ties += t
                a = first+second
                e0 = n*max(2*rho+2, 1+b/p)+(2+abs(alpha))*m
                check(abs(a-4*n**3/(3*p)) <= e0, (n, p, alpha, beta, gamma))
                ratio = (e0+4*n/(3*p)*abs(2*n-p*rho))/d+4*abs(c*n-p)/(3*c*p)
                check(abs(a/d-4/(3*c)) <= ratio, (n, p, c, alpha))
                count += 1
    return count, ties


def residues(u, v, m, r):
    l = lcm(u, m)
    a = Counter((-v*d) % u for d in range(l) if gcd(d, l) == 1 and (d-r) % m == 0)
    check(len(set(a.values())) == 1, (u, v, m, r, a))
    b = sorted(a)
    return b, max(y-x for x, y in zip(b, b[1:]+[b[0]+u]))


def edge(limit):
    # c=2, w=sqrt(2), s=3/4. Crossing at the top requires p=1 mod 4.
    # The unique possible b=2n-p>0 satisfies b^2-b<=p<=b^2.
    flags = bytearray([1])*(2*limit+1)
    flags[:2] = bytes(2)
    for j in range(2, isqrt(2*limit)+1):
        if flags[j]:
            flags[j*j::j] = bytes((2*limit-j*j)//j+1)
    hits = set()
    for p in range(5, 2*limit+1, 4):
        if not flags[p]:
            continue
        b = isqrt(p-1)+1
        if (p+b) % 2 or b*b-b > p:
            continue
        n = (p+b)//2
        if n > limit:
            continue
        check((p-2*n)**2 <= 2*n and b*b >= p and p > n, (n, p))
        phase = F(n*n % p, p)
        check(phase == F(b*b-p, 4*p) and 0 < phase <= F(b, 4*p), (n, p, phase))
        hits.add((n, p))
    if limit >= 41:
        check((41, 73) in hits and F(41**2 % 73, 73) == F(2, 73), "upper crossing")
    return len(hits), len({n for n, p in hits})


def grid_tests(limit):
    check(residues(2, 1, 1, 0) == ([1], 2), "sqrt(2)")
    check(residues(4, 1, 1, 0) == ([1, 3], 2), "2")
    for u in range(1, 31):
        for v in range(1, 8):
            if gcd(u, v) == 1:
                for m in range(1, 13):
                    for r in range(m):
                        if gcd(m, r) == 1:
                            residues(u, v, m, r)
    for n in range(1, limit+1):
        p = 4*n-1
        check(F(n*n % p, p) == F(n % 4, 4)+F(n, 4*p), ("Garcia", n))
    print("Prime grid multiplicities and Garcia phases OK.")


if __name__ == "__main__":
    print("Admissible tests and integral crossings:", sums(100))
    grid_tests(100_000)
    print("Upper-edge pairs and distinct indices:", edge(100_000))
