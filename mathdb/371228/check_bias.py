"""Exact checks for RunBias.pdf, Python >=3.10 and the standard library.

Intervals are rounded outwards in units of 10^(-15) before summation.
Each infinite series is enclosed by including its analytic tail bound.
"""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from math import isqrt

SCALE = 10**15
TYPES = ('odd', 'squarefree', 'prime')


def check(ok, data):
    if not ok:
        raise ArithmeticError(data)


def row_terms(p, e, t):
    """Pair (exponent of the odd step, coefficient) from a local row p^t."""
    if not t:
        return [(0, F(1))]
    if not e:
        return [(t//2, F(1))]
    a = p**e
    return [(t//2, F(a, a-1)), (t-(max(0, t-e)+1)//2, F(-1, a-1))]


def test_local(p, e):
    # Pairs for a+b/sqrt(p). For t=2j,2j+1 the factors are
    # p^(-3j) and p^(-3j-1)/sqrt(p), respectively.
    v = defaultdict(lambda: [F(0), F(0)])
    for t in range(24):
        for j, b in row_terms(p, e, t):
            v[j][t % 2] += b / (p**(3*(t//2)+t % 2))
    for j in range(12):
        a, b = [z*p**(3*j) for z in v[j]]
        if e == 0:
            expected = (F(1), F(1, p))
        elif e == 1:
            expected = ((F(1), F(1, p-1)) if j == 0 else
                        (F(1), F(-(p+1))))
        else:
            c = F(p*p, p*p-1)
            expected = [(F(1), c/p), (c, c*(F(1, p)-1)),
                        (c*(1-p), c*(1-p)/p)][min(j, 2)]
        check((a, b) == expected, (p, e, j, a, b, expected))


def test_periods():
    count = 0
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        for e in (0, 1, 2):
            test_local(p, e)
            count += 12
    print(count, 'local coefficients verified in quadratic fields.')
    count = 0
    for h in range(1, 202, 2):
        for v in (z for z in range(1, h+1, 2) if h % z == 0):
            step = next(i for i in range(1, v+1) if (i*i) % v == 0)
            for k in range(1, 16):
                twice = 1+2*sum((-1)**i for i in range(1, h//(2*k)+1)
                               if i*i % v == 0)
                check(twice == (-1)**((h//step)//(2*k)), ('cut', h, v, k))
                count += 1
    print(count, 'alternating cut sums verified by direct enumeration.')


@cache
def factor(sample, p, multiple):
    """Return rational endpoints for B_(p,j), multiple means j>=2."""
    if sample == 'odd':
        return F(1), F(1)
    z = isqrt((SCALE*SCALE)//p)
    def value(u):
        if sample == 'prime':
            return (1-(p+1)*u)/(1+u/(p-1))
        d = 1+u/p-F(1, p*p)
        if multiple:
            return (1-p)*(1+u/p)/d
        return (1+u/p-u)/d
    # A fractional linear function with positive denominator is monotone.
    ends = (value(F(z, SCALE)), value(F(z+1, SCALE)))
    return min(ends), max(ends)


def scaled_weight(sample, r, spf):
    n = r
    a = b = F(SCALE, r**3)
    while n > 1:
        p = spf[n]
        n //= p
        low, high = factor(sample, p, n % p == 0)
        while n % p == 0:
            n //= p
        ends = (a*low, a*high, b*low, b*high)
        a, b = min(ends), max(ends)
    return a//1, -((-b)//1)


def sieve(n):
    ans = list(range(n+1))
    for p in range(3, isqrt(n)+1, 2):
        if ans[p] == p:
            for j in range(p*p, n+1, 2*p):
                if ans[j] == j:
                    ans[j] = p
    return ans


def tail(sample, n):
    if sample == 'odd':
        rem = F(1, 2*n*n)
    elif sample == 'prime':
        rem = F(2, 3*n*isqrt(n))
    else:
        rem = F(2*(1+isqrt(n).bit_length())+8, n*n)
    return -((-rem*SCALE)//1)


def series(sample, n, length, spf):
    """Outward intervals for the bias divided by the positive factor C."""
    lo = [0]*(length+2)
    hi = [0]*(length+2)
    for r in range(1, n+1, 2):
        a, b = scaled_weight(sample, r, spf)
        for j in range(length+2):
            if r//(2*(j+1)) % 2:
                lo[j] += a
                hi[j] += b
            else:
                lo[j] -= b
                hi[j] -= a
    err = tail(sample, n)
    low = [v-err for v in lo]
    high = [v+err for v in hi]
    yield 'Z', low[0], high[0]
    yield 'B', low[0]-high[1], high[0]-low[1]
    for j in range(length):
        yield ('B'+str(j+1), low[j]-2*high[j+1]+low[j+2],
               high[j]-2*low[j+1]+high[j+2])


def decimal(n):
    sign = '-' if n < 0 else ''
    return f'{sign}{abs(n)//10**8}.{abs(n)%10**8:08d}'


def report(n, length):
    spf = sieve(n)
    for sample in TYPES:
        print(sample, 'N =', n)
        for key, a, b in series(sample, n, length, spf):
            check(a <= b, (key, 'reversed bounds'))
            if key in ('Z', 'B', 'B1', 'B4'):
                if key == 'Z':
                    want = -1
                elif sample == 'odd':
                    want = 1
                else:
                    want = 1 if (sample == 'prime') == (key == 'B4') else -1
                check(min(want*a, want*b) > 0, (key, a, b, sample))
            print(key, decimal(a//10**7), decimal(-((-b)//10**7)))


if __name__ == '__main__':
    ap = ArgumentParser()
    ap.add_argument('--full', action='store_true')
    args = ap.parse_args()
    test_periods()
    report(65536 if args.full else 32768, 12 if args.full else 6)
