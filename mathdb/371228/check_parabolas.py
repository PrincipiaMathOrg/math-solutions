"""Exact frequency checks and finite arithmetic examples for Parabolas.pdf.

Python 3.10 or later. No input files. The empirical moments in the final
table use floats after all the bucket multiplicities have been counted.
"""
from collections import Counter
from fractions import Fraction as F
from math import isqrt, sqrt, fsum
from argparse import ArgumentParser


def check(ok, data):
    if not ok:
        raise ArithmeticError(data)


def collision(q, p, shift=0):
    h = 2*p+2
    j = h+2
    c = (p+1)*q
    pairs = (((h, 1), (j, (h+1)*c-1)), ((j, c+1), (h, h*c-1)))

    def signature(points):
        s = a = b = 0
        for i, (v, u) in zip((0, p), points):
            l = u+shift*q*v
            check((i+shift)*q*v < l < (i+shift+1)*q*v and l % q,
                  ('frequency strip', q, p, shift, v, l))
            s += v
            a += l
            b += F(l*l, v)
        return s, a, b

    check(pairs[0] != pairs[1] and signature(pairs[0]) == signature(pairs[1]),
          ('collision', q, p))


def strip_check(q, h, b, c):
    """Check signed overlaps of frequency ranges residue by residue."""
    def sign(l, z):
        i = l+z*q*h
        return 0 if i == 0 or abs(i) >= q*h else (1 if i > 0 else -1)
    counts = Counter()
    for l in range(-(b+1)*q*h+1, (1-b)*q*h):
        if l % q:
            counts[l % q] += sign(l, b)*sign(l, c)
    expected = h*(2*(c == b)-(abs(b-c) == 1))
    check(all(counts[r] == expected for r in range(1, q)), ('overlap', q, h, b, c))


def exact_tests():
    for q in range(2, 33):
        for p in range(1, 61):
            for shift in (-17, 0, 11):
                collision(q, p, shift)
    for q in range(2, 13):
        for h in range(1, 17):
            for b in range(-3, 4):
                for c in range(-3, 4):
                    strip_check(q, h, b, c)
    print('5580 frequency collisions and 8624 signed overlaps verified.')


def cut(n, h):
    return (n+h*h)**2//(4*n*h*h) if n >= h*h else 0


def histogram(n, lo, hi):
    """Actual multiplicities for lo <= k <= hi, both source parities."""
    a = [[0]*(hi-lo+1) for _ in range(2)]
    first = cut(n, hi+1)
    old = isqrt(n*first)
    for j in range(first+1, cut(n, lo-1)+1):
        x = isqrt(n*j)
        k = x-old
        if lo <= k <= hi:
            a[j % 2][k-lo] += 1
        old = x
    return a


def sample(k0, r):
    n = 2*r*k0**3
    length = k0+7
    a = histogram(n, k0, k0+length-1)
    z = [[], []]
    for i in range(length):
        k = k0+i
        om = n/(2*k**3)
        for s in range(2):
            z[s].append((a[s][i]-om/2)/sqrt(om))

    def moment(f):
        return fsum(f(i) for i in range(k0))/k0
    y, x = z
    var = moment(lambda i: y[i]**2)
    adj = moment(lambda i: y[i]*y[i+1])
    parity = moment(lambda i: y[i]*x[i])
    far = moment(lambda i: y[i]*y[i+2])
    window = moment(lambda i: sum(y[i:i+8])**2)
    print(k0, r, *('%.7f' % v for v in (var, adj, parity, far, window)), flush=True)


if __name__ == '__main__':
    ap = ArgumentParser()
    ap.add_argument('--full', action='store_true')
    args = ap.parse_args()
    exact_tests()
    print('K R second-moment adjacent opposite-parity two-apart eight-term')
    for r in (8, 32, 128, 512):
        sample(65536 if args.full else 16384, r)
