"""Exact Sturm counts for negative roots of the blade Q_j polynomials."""
from __future__ import annotations

from fractions import Fraction
from functools import reduce
from math import gcd, lcm
from sys import argv

from compute import gamma_polynomials


def trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p


def rem_fraction(a, b):
    a = list(map(Fraction, a))
    b = list(map(Fraction, b))
    while len(a) >= len(b) and a:
        shift = len(a) - len(b)
        factor = a[-1] / b[-1]
        for i, bi in enumerate(b):
            a[shift + i] -= factor * bi
        trim(a)
    return a


def primitive_neg(p):
    den = lcm(*(x.denominator for x in p))
    out = [-int(x * den) for x in p]
    content = reduce(gcd, out, 0)
    return trim([x // content for x in out])


def sturm(p):
    p = trim(p[:])
    if len(p) == 1:
        return [p]
    seq = [p, [i * p[i] for i in range(1, len(p))]]
    while seq[-1] and len(seq[-1]) > 1:
        r = rem_fraction(seq[-2], seq[-1])
        if not r:
            break
        seq.append(primitive_neg(r))
    return seq


def sign_at_zero_plus(p):
    return next((1 if x > 0 else -1) for x in p if x)


def sign_at_infty(p):
    return 1 if p[-1] > 0 else -1


def variations(signs):
    return sum(x != y for x, y in zip(signs, signs[1:]))


def positive_roots(p):
    seq = sturm(p)
    return (variations([sign_at_zero_plus(s) for s in seq])
            - variations([sign_at_infty(s) for s in seq]), seq)


if __name__ == '__main__':
    J = int(argv[1]) if len(argv) > 1 else 20
    for j, q in enumerate(gamma_polynomials(J)):
        p = [(-1)**i * x for i, x in enumerate(q)]
        count, seq = positive_roots(p)
        print(j, 'degree', len(q) - 1, 'positive roots of Q(-t)', count,
              'squarefree', len(seq[-1]) == 1)
        assert count == len(q) - 1 and len(seq[-1]) == 1, j
