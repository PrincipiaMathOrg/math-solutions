"""Exact interval checks for Section 7 of Root counts for bounded exponents.

Run with Python 3. No input files, external packages or floating-point arithmetic.
Fractions are constructed from decimal strings or integers. All checks stay on
when running with -O.
"""
from fractions import Fraction as F


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def atan_inverse(n, terms=20):
    x = F(1, n)
    s = sum((-1)**j * x**(2*j+1) / (2*j+1) for j in range(terms))
    d = (-1)**terms * x**(2*terms+1) / (2*terms+1)
    return min(s, s+d), max(s, s+d)


def neg_log(z, terms=112):
    """Enclose -log(z) = 2 atanh((1-z)/(1+z)) for 0 < z < 1."""
    require(0 < z < 1, "logarithm argument")
    x = (1-z)/(1+z)
    s = 2*sum(x**(2*j+1)/(2*j+1) for j in range(terms))
    return s, s+2*x**(2*terms+1)/((2*terms+1)*(1-x*x))


def comb(z, alternate, end=5):
    s = 1+2*sum((-1 if alternate else 1)**m*z**(m*m) for m in range(1, end+1))
    e = 2*z**((end+1)**2)/(1-z**(2*end+3))
    return s-e, s+e


def shift(z, lam):
    f, g = comb(z, True), comb(z**4, False)
    require(f[0] > 0 and lam[0] > 0, "positive factors")
    return lam[0]*f[0]-g[1], lam[1]*f[1]-g[0]


def tail(z):
    return 4*z**4/(1-3*z**5)


def main():
    p, q = atan_inverse(5), atan_inverse(239)
    pi = 16*p[0]-4*q[1], 16*p[1]-4*q[0]
    ll, lh = F("1.23606797749978"), F("1.23606797749980")
    require((ll+1)**2 < 5 < (lh+1)**2, "lambda")
    l, u = F("0.09550739"), F("0.09565")
    z0, z1 = F("0.09550739283"), F("0.09550739284")
    require(0 < l < z0 < z1 < u < F(1, 10), "interval nesting")
    require(shift(z0, (ll, lh))[0] > 0 > shift(z1, (ll, lh))[1], "D at endpoints")
    jmax = u**4+tail(u**4)
    require(shift(u, (ll, lh))[1]+4*jmax < 0, "all phases before upper cutoff")
    kmin = F("0.1176")
    require(ll*(l-tail(u)) > kmin, "K lower bound")
    err = 18*lh*u**8/(1-3*u**7)+32*u**15/(1-3*u**20)
    dl, dh = F("2.4704"), F("2.4706")
    require(dl < ll*(2-8*u**3)+8*l**3-err, "lower bound for -D'")
    require(lh*(2-8*l**3)+8*u**3+err < dh, "upper bound for -D'")
    cl, ch = F("1.5354"), F("1.5384")
    require((cl*pi[1]*u)**2*2*neg_log(l)[1] < 1, "lower bound for -C'")
    require((ch*pi[0]*l)**2*2*neg_log(u)[0] > 1, "upper bound for -C'")
    L0l, L0h = F("0.68986669"), F("0.68986670")
    require((L0l*pi[1])**2 < 2*neg_log(z1)[0], "lower bound for L0")
    require((L0h*pi[0])**2 > 2*neg_log(z0)[1], "upper bound for L0")
    lo, hi = F("0.0001031"), F("0.0001043")
    require(lo < cl * 2*l**4 * kmin/(kmin+4*u**4) / dh, "lower loss")
    require(ch * 2*jmax / dl < hi, "upper loss")
    require(F("0.689762") < L0l-hi < L0h-lo < F("0.689764"), "average")
    print("All rational comparisons proved for q=1/2.")
    print("0.68986669 < L0 < 0.68986670")
    print("0.689762   < L1 < 0.689764")
    print("0.0001031 <= L0 - L1 <= 0.0001043")


if __name__ == "__main__":
    main()
