"""Finite arithmetic checks for Counting unimodal and log-concave cyclotomic products.

Run python check_growth.py. Only the standard library is needed. No timing,
floating-point evaluations, network access, or optimization-sensitive asserts.
The analytic estimates and limiting statements are proved in the paper.
"""
from fractions import Fraction as Q
from functools import cache
from math import factorial, gcd, isqrt


def require(ok, *why):
    if not ok:
        raise ArithmeticError(why)


def prime(p):
    return p > 1 and all(p % j for j in range(2, isqrt(p)+1))


def kernel():
    primes = [p for p in range(2, 102) if prime(p)]
    a = sum(Q((-1)**(j+1), 2**j * j) for j in range(1, 8)) / 2
    b = Q(1, 100)
    for p in primes[2:]:
        u = Q(1, p-1)
        b += u**2 - u**3/2 + u**4/3
    r = 2*sum(Q(1, j*3**j) for j in (1, 3, 5))
    e = sum(Q(1, factorial(j)) for j in range(8))
    A, B, R, E = Q(203, 1000), Q(1, 8), Q(69, 100), Q(1359, 500)
    require(a < A and b < B and r > R and e > E, "series bounds")
    z = B/R
    err = 4*(A+B)/E + 2*(z**2/(1-z) + (A/R)*((1-z)**-2-1))
    require(err == Q(340060342, 399120633) and err < Q(22, 25), err)
    print("Bound in (15):", err, "< 22/25")

    # Test (14) on H(t)=t^q. Its integral against exp(-ct) is q!/c^(q+1).
    seen = 0
    for p in primes:
        for q in (2, 4, 6):
            k = q+1
            c = Q(p-1, p)
            geometric = 1 / (1-Q(1, p**k))
            direct = (c + c**-k*(1-Q(1, p**q))/p)*geometric
            transformed = (c + c**-k/p - Q(1, (p-1)**k))*geometric
            require(direct == transformed, "Jacobian", p, q)
            if p == 2:
                require(transformed == 2**q, "dilation at two")
            else:
                mixed = c + c**-k/p - c*(c**-k - 1)*(geometric-1)
                require(mixed == transformed, "difference operator", p, q)
            seen += 1
    print("Dilation moment identities:", seen)


def bounds_atan_inverse(k):
    partial = sum(Q((-1)**j, (2*j+1)*k**(2*j+1)) for j in range(24))
    return partial, partial + Q(1, 49*k**49)


def leading_constant():
    # Machin's identity and alternating arctangent series. For zeta(3),
    # round each summand down in fixed point and bound the integral tail.
    l5, u5 = bounds_atan_inverse(5)
    l239, u239 = bounds_atan_inverse(239)
    lo_pi, hi_pi = 16*l5-4*u239, 16*u5-4*l239
    n, scale = 100000, 10**25
    total = sum(scale//k**3 for k in range(1, n+1))
    zeta_lo = Q(total, scale) + Q(1, 2*(n+1)**2)
    zeta_hi = Q(total+n, scale) + Q(1, 2*n**2)
    lo, hi = Q(35760805310, 10**10), Q(35760805311, 10**10)
    require(0 < lo_pi < hi_pi and 0 < zeta_lo < zeta_hi, "intervals")
    require(lo**2 < 105*zeta_lo/hi_pi**2 and 105*zeta_hi/lo_pi**2 < hi**2,
            "leading constant")
    print("3.5760805310 < sqrt(105 zeta(3))/pi < 3.5760805311")


def multiply(f, g, length=None):
    L = len(f)+len(g)-1
    if length is not None:
        L = min(L, length)
    values = [0]*L
    for j, b in enumerate(g[:L]):
        if b:
            for i, a in enumerate(f[:L-j]):
                values[i+j] += a*b
    return tuple(values)


def product(items, length=None):
    y = (1,)
    for f in items:
        y = multiply(y, f, length)
    return y


@cache
def phi(n):
    # Construct the polynomial exactly by monic long division.
    f = [-1]+[0]*(n-1)+[1]
    for d in range(1, n):
        if n % d:
            continue
        g = phi(d)
        q = [0]*(len(f)-len(g)+1)
        support = [(j, b) for j, b in enumerate(g) if b]
        for i in range(len(q)-1, -1, -1):
            q[i] = f[i+len(g)-1]
            for j, b in support:
                f[i+j] -= q[i]*b
        require(not any(f), "nonzero remainder", n, d)
        f = q
    return tuple(f)


def dilate(f, d):
    g = [0]*(1+(len(f)-1)*d)
    g[::d] = f
    return tuple(g)


def labels():
    seen = 0
    for a in range(4, 41):
        if prime(a):
            continue
        for d in range(1, 21):
            if gcd(a, d) != 1:
                continue
            factors = [a*e for e in range(1, d+1) if d % e == 0]
            require(factors[-1] == a*d and not any(map(prime, factors)), "order")
            require(dilate(phi(a), d) == product(phi(j) for j in factors),
                    "smooth label", a, d)
            seen += 1
    print("Coprime dilation identities:", seen)


def end_checks():
    ids = [4]*5 + [8] + [9]*3 + [25, 30]
    C = product(phi(n) for n in ids)
    half = (1, 1, 5, 7, 13, 21, 29, 41, 57, 68, 89, 101, 118, 130, 144,
            153, 162, 170, 177, 180, 197, 198, 217, 229, 241, 260, 273,
            285, 299, 300, 308)
    require(C == half+half[-2::-1], "seed")
    short = product(phi(n) for n in (6, 25, 30))
    require(short == tuple(int(j in (0, 10, 15, 20, 30)) for j in range(31)),
            "short identity")
    # Independent expansion of the prefix before the signed labels appear.
    for h in range(1, 61):
        L = 2*h+1
        B = product((dilate(phi(p), p*i) for i in range(1, h+1)
                     for p in (2, 3)), L)
        for seed in (C, phi(2)):
            seq = product(((1, -1), seed, B), L)
            require(len(seq) == L and min(seq) >= 0, "prefix", h)
    for H in range(12, 151):
        for e in (0, 1):
            ell = H+e
            b = ell**2-1-5*H-H*(H-1)//2-e*H-1
            require(b >= 0, "power", H, e)
            # Binary digit with index 1 occurs once in addition to b copies.
            f = product([C[:3]]*H+[phi(2)]*e+[phi(4)]*(b+1), 3)
            require(f == (1, ell, ell**2-1), "saturation", H, e)
            for u in range(1, ell):
                v = ell-u
                require(u*u+u*v+v*v < f[2], "split", u, v)
    # Scale u_j by j! for integer recurrence. Compare neighboring ratios.
    prev, cur = 1, 1
    for j in range(1, 1001):
        nxt = cur+j*prev
        diff = (j+1)*cur*cur-j*prev*nxt
        require(diff == 0 if j == 1 else diff > 0, "end limit", j)
        prev, cur = cur, nxt
    print("Degree-60 seed, 120 prefixes, 278 saturation tests and 1000 ratios")


def fillings():
    count = 0
    for cap in range(2, 21):
        bits = 1
        top = 0
        for h in range(2, 101):
            for _ in range(cap):
                bits |= bits << h
            top += h*cap
            if h >= 3:
                allowed = ((1 << (top+1))-1) ^ (2 | (1 << (top-1)))
                require(bits == allowed, "filling", cap, h)
                count += 1
    print("Exact bounded-multiplicity degree intervals:", count)


if __name__ == "__main__":
    kernel()
    leading_constant()
    labels()
    end_checks()
    fillings()
