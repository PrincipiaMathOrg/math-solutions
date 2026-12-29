"""Exact Descartes bounds and short sign witnesses for the small entropy polynomials.

Python 3.10+. Installing gmpy2 is recommended for fast large-integer products.
It is optional and does not change the algorithm or the results.
"""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from collections import Counter
from functools import cache
from math import comb, gcd, lcm
try:
    from gmpy2 import mpz as Nat
except ImportError:
    Nat = int


def require(ok, *details):
    if not ok:
        raise ArithmeticError(details)


def counts(k, r):
    """Table cutoffs. The second cutoff only describes the finite rows."""
    a = (k if k <= 10 else 8 if k == 11 else 6 if k == 12 else
         7 if k <= 16 else 6 if k <= 22 else 5 if k <= 27 else
         4 if k <= 32 else 3 if k <= 38 else 2 if k <= 47 else 1)
    if k >= 48:
        require((k, r) == (48, 1), "outside census")
        return 4
    b = (k if k <= 30 else 30 if k == 31 else 28 if k <= 35 else
         27 if k <= 43 else 26 if k <= 46 else 25)
    return 2 + 2*(r >= a) + 2*(r >= b)


@cache
def parameters(k, r):
    d = 1 << 72
    lo, hi = 0, d
    while lo+1 < hi:
        m = (lo+hi)//2
        if m**r * (m+d)**(k-r) < d**k:
            lo = m
        else:
            hi = m
    require(lo**r * (lo+d)**(k-r) < d**k < hi**r * (hi+d)**(k-r),
            "alpha", k, r)
    return k*lo, k*hi, r*d


@cache
def differences(k, b):
    # LCM times the Newton coefficients, via successive differences.
    scale = lcm(*range(1, k+1))
    row = [comb(k+b*j, k)*(scale//(j+1)) for j in range(k)]
    out = []
    while row:
        out.append(row[0])
        row = [v-u for u, v in zip(row, row[1:])]
    require(min(out) > 0, "positive differences", k, b)
    return tuple(out)


def homogeneous(data, X, Y):
    """Sum data[j] X^j Y^(len(data)-1-j), by balanced multiplication."""
    def rec(a, b):
        if a+1 == b:
            return data[a]
        m = (a+b)//2
        return yp(b-m)*rec(a, m) + xp(m-a)*rec(m, b)

    @cache
    def xp(n):
        return X**n

    @cache
    def yp(n):
        return Y**n

    answer = rec(0, len(data))
    xp.cache_clear()
    yp.cache_clear()
    return answer


def pair(k, r, u, v):
    """The two nonnegative homogeneous forms F,G, with alpha separated."""
    def both(b):
        U = u**b
        W = v**b-U
        short = W//(v-u) if v != u else b*v**(b-1)
        return short**k, homogeneous(differences(k, b), U, W)
    kr, hr = both(r)
    kk, hk = both(k)
    return v**(k-r)*kr*hk, kk*hr


def sign(param, f, g):
    lo, hi, d = param
    if lo*f > d*g:
        return 1
    if hi*f < d*g:
        return -1
    if f == g == 0:
        return 0
    raise ArithmeticError("refine the parameter bracket")


def point(k, r, a, b):
    u, v = pair(k, r, a, b)
    s = sign(parameters(k, r), u, v)
    require(s != 0, "endpoint zero", k, r, a, b)
    return s


def changes(s):
    return sum(i != j for i, j in zip(s, s[1:]))


GRID = (0, 50, 109, 114, 120, 122, 123, 125, 136, 144, 145, 147, 148, 200)


def lower(k, r):
    signs = [point(k, r, a, 200) for a in GRID]
    require(signs[0] == signs[-1] == 1, "outer signs")
    return changes(signs)


def upper(k, r, left, right):
    """Use x=(c+a*y)/(d+b*y) to cover (a/b,c/d) in reverse order."""
    a, b = left
    c, d = right
    require(0 <= a <= b and 0 < c <= d and a*d < b*c, "interval")
    # Both forms have nonnegative coefficients in y. At y=1 each
    # form is therefore at least as large as every coefficient of it.
    size = max(pair(k, r, a+c, b+d))
    width = (size.bit_length()+7)//8
    base = Nat(1) << (8*width)
    f, g = pair(k, r, c+a*base, d+b*base)
    length = width*((k+r)*(k-1)+1)
    A = f.to_bytes(length, byteorder="little")
    B = g.to_bytes(length, byteorder="little")
    param = parameters(k, r)
    signs = []
    for i in range(0, length, width):
        s = sign(param, int.from_bytes(A[i:i+width], "little"),
                 int.from_bytes(B[i:i+width], "little"))
        if s:
            signs.append(s)
    require(signs, "zero form", k, r)
    return changes(signs)


def check(k, r):
    witness = lower(k, r)
    want = counts(k, r)
    require(witness == want, "sign witnesses", k, r, witness, want)
    v = upper(k, r, (0, 1), (1, 1))
    if v == want:
        return v, []
    # For the 63 cases with surplus variations a single cut suffices.
    special = {(31, 29): (20, 27), (35, 27): (8, 11)}
    choices = ([(1, 2), (3, 5), (2, 3), (5, 7)] if (k, r) not in special
               else [special[k, r]])
    for cut in choices:
        point(k, r, *cut)
        bound = upper(k, r, (0, 1), cut) + upper(k, r, cut, (1, 1))
        require(bound >= want, "inconsistent signs and upper bound", k, r, cut)
        if bound == want:
            return v, [cut]
    raise ArithmeticError(("insufficient upper bound", k, r, want, v))


def run_one(kr):
    k, r = kr
    v, cuts = check(k, r)
    return k, r, v, cuts


def six_roots():
    scale = 100000
    samples = [(0, 1), (1, 3), (1, 2), (2, 3), (5, 7), (20, 27), (3, 4)]
    require(97752**30*197752 < scale**31 < 97753**30*197753, "short bracket")
    values = []
    for a, b in samples:
        f, g = pair(31, 30, a, b)
        values.append(scale*30*g//(31*f))
    require(values == [96774, 145033, 96995, 98651, 97135, 97757, 97742],
            "seven samples")
    print("Short certificate for (31, 30):", values)


def run(args):
    if args.pair:
        k, r = args.pair
        require(1 <= r < k <= 47 or (k, r) == (48, 1), "outside census")
        v, cuts = check(k, r)
        print("Pair", (k, r), "full variations", v, "cuts", cuts,
              "simple roots", counts(k, r))
        return
    six_roots()
    pairs = [(k, r) for k in range(2, 48) for r in range(1, k)]
    pairs.append((48, 1))
    if args.jobs == 1:
        results = list(map(run_one, pairs))
    else:
        require(args.jobs >= 1, "number of jobs")
        with ProcessPoolExecutor(max_workers=args.jobs) as pool:
            results = list(pool.map(run_one, pairs, chunksize=4))
    require([(k, r) for k, r, _, _ in results] == pairs, "missing pair")
    total, reduced, cuts_used, upper_table = (Counter() for _ in range(4))
    for k, r, v, cuts in results:
        n = counts(k, r)
        upper_table[v, n] += 1
        cuts_used.update(cuts)
        if args.list:
            print(k, r, n, v, cuts)
        if k < 48:
            total[n] += 1
            if gcd(k, r) == 1:
                reduced[n] += 1
    require(total == {2: 167, 4: 712, 6: 202}, "total")
    require(reduced == {2: 119, 4: 443, 6: 133}, "coprime")
    require(upper_table == {(2, 2): 139, (4, 2): 28, (4, 4): 678,
                            (6, 4): 35, (6, 6): 202}, "variation counts")
    require(cuts_used == {(1, 2): 48, (3, 5): 10, (2, 3): 1, (5, 7): 2,
                          (20, 27): 1, (8, 11): 1}, "cuts")
    print("All pairs through k=47, by simple root count:", dict(sorted(total.items())))
    print("Coprime pairs:", dict(sorted(reduced.items())))
    print("Additional pair (48, 1): four simple roots")
    print("Full variations and final counts:", dict(sorted(upper_table.items())))
    print("Single cuts:", dict(sorted(cuts_used.items())))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--pair", nargs=2, type=int, metavar=("K", "R"))
    parser.add_argument("--list", action="store_true")
    run(parser.parse_args())
