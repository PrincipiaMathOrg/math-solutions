"""Independent integer and rational checks for Quarters. Python 3.10+.

No Lean output, class-number table or numerical special functions are used.
The base run checks all moduli up to 6000 and quadratic moments through 600.
"""
from collections import Counter
from fractions import Fraction as F
from math import gcd, isqrt, prod
from argparse import ArgumentParser


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def weighted_classes(bound):
    """h*(-d), by enumeration with -a < b <= a <= c and b >= 0 if a=c."""
    h = [0] * (bound + 1)
    for a in range(1, isqrt(bound // 3) + 1):
        for b in range(1-a, a+1):
            for c in range(a + (b < 0), (bound + b*b)//(4*a) + 1):
                if gcd(a, b, c) == 1:
                    h[4*a*c-b*b] += 1
    h[3] = F(h[3], 3)
    h[4] = F(h[4], 2)
    return h


def factors(n):
    f = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            n //= p
            f[p] = f.get(p, 0) + 1
        p += 1
    if n != 1:
        f[n] = 1
    return f


def U(p, k):
    return (p**k-1)//(p-1)


def leg(a, p):
    u = pow(a, (p-1)//2, p)
    require(u in (1, p-1), (a, p, u))
    return 1 if u == 1 else -1


def mixed(h, p, q, i, j):
    A, B = i//2, (j+1)//2
    one = (U(p, A+1)-leg(p, q)*U(p, A))*h[q]
    two = U(p, (i+1)//2)*h[p*q]
    return U(q, B)*(one+two), U(q, B)*(one-two)


def same(h, p, q, i, j):
    return U(p, (i+1)//2)*(U(q, j//2+1)+leg(p, q)*U(q, j//2))*h[p]


def central_moment(n, fac):
    # The values below are twice the centered sawtooth sums.
    distribution = Counter(k*k % n for k in range(n))
    start = sum((2*r-n+1)*m for r, m in distribution.items())
    t = [start]
    for j in range(1, n+1):
        t.append(t[-1]+2*n-2*n*distribution[n-j])
    require(t[-1] == start and sum(t[:-1]) == 0, ("period", n))
    s = 3*sum(v*v for v in t[:-1])
    c = 0
    for u in range(n):
        g = gcd(2*u, n)
        r = u*u % g
        c += g*g-1-6*r*(g-r)
    require(s == n*n*c, ("second moment", n))
    b = fac.get(2, 0)
    v = (3-F(5, 2**b)) if b else 1
    for p, j in fac.items():
        if p != 2:
            v *= 1+F(1, p)-F(1, p**(j+1))
    require(s == n**4*v - n**3, ("product", n))
    require(3*max(map(abs, t))**3 <= 16*n*s, ("peak", n))
    return t


def check(bound=6000, moments=600):
    require(bound >= 15 and 0 < moments <= bound, "select bound >= 15 and moments <= bound")
    h = weighted_classes(bound)
    require((h[3], h[15]) == (F(1, 3), 2), "base cases")
    count = Counter()
    f = [0] * (bound+1)
    for n in range(1, bound+1):
        a = factors(n)
        root = prod(p**(i//2) for p, i in a.items())
        divisors = [1]
        for p, i in a.items():
            divisors = [v*p**k for v in divisors for k in range(i+1)]
        H = sum(h[d] for d in divisors if d % 4 in (0, 3))
        S = F(sum(k*k % n for k in range(n)), n)
        f[n] = sum(isqrt(n*j) for j in range(1, n//4+1)) - F(n*n-1, 12)
        require(S == F(n-root, 2)-H, ("complete residue formula", n))
        rhs = (F((n-1)*(1-n%4), 8) + F(root-1, 4)
               - F(int(n%2 == 0), 8) + F(int(n%4 == 0), 2) - F(H, 2))
        require(f[n] == rhs, ("quarter sum", n))
        if n <= moments:
            central_moment(n, a)
        if n%2 == 0:
            continue
        if root == 1:
            require(f[n] == (F(1-n, 4) if n%4 == 3 else 0) - F(H, 2), ("7.3", n))
            v = sum((-1)**len(factors(n//d)) *
                    ((F(1-d, 2) if d%4 == 3 else 0)-2*f[d]) for d in divisors)
            require(v == (h[n] if n%4 == 3 else 0), ("7.4", n))
            count["7.3 and 7.4"] += 1
        if len(a) != 2:
            continue
        p, q = sorted(a, key=lambda u: (u%4, u))
        if q%4 == 1:
            continue
        i, j = a[p], a[q]
        if p%4 == 1:
            good, wrong = mixed(h, p, q, i, j)
            require(H == good and H != wrong, ("7.1", n))
            gap = good - wrong
            lower = 2*U(p,(i+1)//2)*U(q,(j+1)//2)*h[p*q]
            require(gap == lower and gap >= 4, ("gap", n))
            require((gap == 4) == (i <= 2 and j <= 2 and h[p*q] == 2),
                    ("gap equality", n))
            count["7.1 corrected"] += 1
            if n == 15:
                print(f"N=15, actual {S}, printed {F(n-root,2)-wrong}, corrected {F(n-root,2)-good}")
        else:
            require(H == same(h, p, q, i, j)+same(h, q, p, j, i), ("7.2", n))
            count["7.2"] += 1
    print(f"Residue and quarter formulas checked on 1..{bound}")
    print(f"Second moments, product and peak inequality checked on 1..{moments}")
    for key, size in sorted(count.items()):
        print(f"{key} checked at {size} moduli")
    listed = [15,35,51,91,115,123,187,235,267,403,427]
    ht = weighted_classes(max(listed))
    equality = set()
    for d in listed:
        p, q = sorted(factors(d), key=lambda t: t%4)
        require(p*q == d and (p%4,q%4) == (1,3) and ht[d]==2, ("class two",d))
        for i in (1,2):
            for j in (1,2):
                n = p**i*q**j
                printed = F(n - p**(i//2)*q**(j//2), 2) - mixed(ht,p,q,i,j)[1]
                actual = F(sum(k*k % n for k in range(n)), n)
                require(printed-actual == 4, ("listed gap",n))
                equality.add(n)
    require(len(equality) == 44, "distinct witnesses")
    print("44 equality witnesses verified by direct summation")
    print("Finite checks passed")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bound", type=int, default=6000)
    parser.add_argument("--moments", type=int, default=600)
    args = parser.parse_args()
    check(args.bound, args.moments)
