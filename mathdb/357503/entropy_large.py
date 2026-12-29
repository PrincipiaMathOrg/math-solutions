"""Four-root certificates for all k >= 48 and 1 <= r < k.

This checks the finite window by exact integer bounds and checks the numerical
inequalities of the analytic proof for k >= 512. Python standard library only.
"""
from fractions import Fraction as Q
from math import comb


def require(ok, *details):
    if not ok:
        raise ArithmeticError(details)


def weight(k, a, b):
    # All T_n scaled by the common b^(4k).
    x = b**(4*k)
    T = [x]
    for n in range(1, 4*k+1):
        x, rem = divmod(x*(k+n)*a, n*b)
        if rem:
            raise ArithmeticError((k, n))
        T.append(x)
    return T


def bounds(k, T, r):
    last = 4*k//r
    lo = sum(T[r*j]//(j+1) for j in range(last+1))
    # beyond 4k the consecutive T ratios are <3/4
    return lo, lo+last+1+3*T[-1]


def compare(k, r, num, den, precision=1024):
    # Sign of alpha - r*num/(k*den). Zero flags an inconclusive bound.
    a = r*num*precision//(k*den)
    b = precision
    c = b**k
    if a**r*(a+b)**(k-r) > c:
        return -1
    if (a+1)**r*(a+1+b)**(k-r) < c:
        return 1
    return 0


def verify(start, end):
    summary = {}
    for a, b, want in [(1, 4, -1), (1, 2, 1), (3, 5, -1)]:
        cases = refined = maxb = 0
        for k in range(start, end+1):
            T = weight(k, a, b)
            L, U = bounds(k, T, k)
            for r in range(1, k):
                A, B = bounds(k, T, r)
                cases += 1
                if want == -1:
                    if k*U < r*A or (2*r >= k and (2*k-r)*U < k*A):
                        continue
                    num, den = A, U
                else:
                    if (9*k-r)*L > 8*k*B:
                        continue
                    num, den = B, L
                refined += 1
                bits = 10
                s = compare(k, r, num, den, 1 << bits)
                if s != want:
                    raise ArithmeticError((k, r, a, b, want, s))
                maxb = max(maxb, bits)
        summary[a,b] = (cases, refined, maxb)
        print("Point", Q(a, b), "pairs", cases, "refined", refined, "bits", maxb, flush=True)
    return summary


def logarithm(x):
    # atanh series. The error bound is valid for either sign.
    z = (x-1)/(x+1)
    main = 2*sum(z**(2*i+1)/(2*i+1) for i in range(40))
    err = 2*abs(z)**81/(81*(1-z*z))
    return main-err, main+err


def rate(x, u):
    a, b = logarithm(1+u)
    c, d = logarithm(u)
    f, g = logarithm(x)
    return (1+u)*a-u*d+u*f, (1+u)*b-u*c+u*g


def below_exp(x):
    require(x > 0, "positive argument")
    term = s = Q(1)
    for i in range(1, 101):
        term *= x/i
        s += term
    return s


def analytic():
    rows = [(Q(1, 4), Q(1), Q(1, 4), Q(1, 2), Q(1, 4)),
            (Q(3, 5), Q(2), Q(6, 5), Q(15, 8), Q(1, 100)),
            (Q(3, 5), Q(2), Q(11, 8), Q(13, 8), Q(1, 40))]
    for x, N, a, b, d in rows:
        for u in (a, b):
            require(rate(x, u)[0]-rate(x, N)[1] > d, "rate", x, u, d)

    k, l, h = 512, Q(113, 5), Q(23)
    require(l*l < k < h*h, "square roots")
    require(below_exp(Q(k, 4)) > 4*k*k*h, "quarter")
    require(7/below_exp(Q(k, 64)-Q(1, 16)) + Q(1, 3) + 32/(9*l) < Q(1, 2),
            "half", 1)
    require(2*h/2**k + 2/below_exp(Q(k, 28)) < Q(1, 16*k), "half", 2)
    require(comb(2*k, k)*Q(3, 5)**k > 100, "first sample")
    require(Q(comb(3*k, k), comb(2*k, k))*Q(3, 5)**k > 100, "second sample")
    tail = Q(9, 10)**k
    require(Q(1, 10000)+Q(1, 200)+Q(1, 3)+tail/(1-tail) < Q(17, 50),
            "tail")
    require(1+Q(4, 33) > Q(51, 50)*(1+Q(1, k)), "near endpoint")
    require(below_exp(Q(k, 100)) > 24, "middle")
    require(below_exp(Q(k, 40)) > Q(17, 50)*k*(Q(13*k, 8)+1), "small step")
    print("Six endpoint rate bounds and the numerical inequalities at k=512 hold.")


if __name__ == "__main__":
    analytic()
    result = verify(48, 511)
    require(result == {(1, 4): (129224, 0, 0), (1, 2): (129224, 0, 0),
                       (3, 5): (129224, 1083, 10)}, "range totals")
    print("All 387672 interior signs are strict.")
