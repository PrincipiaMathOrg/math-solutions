"""Exact finite certificates for successive Q_j root interlacing.

Sturm chains isolate all roots of Q_j(-t) in rational intervals. Repeated
bisection separates the intervals for consecutive j, after which the labels
must alternate. This proves a finite range only; it is not an all-j theorem.
"""
from __future__ import annotations

from fractions import Fraction as F
from sys import argv

from compute import gamma_polynomials
from roots import sturm, variations


def value(p, x):
    v = F(0)
    for a in p[::-1]:
        v = v * x + a
    return v


def variation_at(seq, x):
    signs = [(1 if v > 0 else -1) for p in seq if (v := value(p, x))]
    return variations(signs)


def root_count(seq, a, b):
    return variation_at(seq, a) - variation_at(seq, b)


def bound(p):
    top = abs(p[-1])
    return F(2 + max((abs(a) + top - 1) // top for a in p[:-1]))


def split_not_root(p, a, b):
    for den in range(2, len(p) + 5):
        for num in range(1, den):
            x = a + (b - a) * F(num, den)
            if value(p, x):
                return x
    raise AssertionError('no nonroot rational split')


def isolate(p, seq, a, b):
    n = root_count(seq, a, b)
    if not n:
        return []
    if n == 1:
        return [(a, b)]
    c = split_not_root(p, a, b)
    return isolate(p, seq, a, c) + isolate(p, seq, c, b)


def refine(p, seq, interval):
    a, b = interval
    c = split_not_root(p, a, b)
    return (a, c) if root_count(seq, a, c) else (c, b)


def interlaces(p, q):
    sp, sq = sturm(p), sturm(q)
    ip = isolate(p, sp, F(0), bound(p))
    iq = isolate(q, sq, F(0), bound(q))
    assert len(ip) == len(p) - 1 and len(iq) == len(q) - 1
    for _ in range(512):
        overlap = False
        for i, (a, b) in enumerate(ip):
            for k, (c, d) in enumerate(iq):
                if max(a, c) < min(b, d):
                    ip[i] = refine(p, sp, (a, b))
                    iq[k] = refine(q, sq, (c, d))
                    overlap = True
        if not overlap:
            break
    else:
        raise AssertionError('overlapping root intervals after 512 refinements')
    tagged = sorted([(a, 'p') for a, _ in ip] + [(a, 'q') for a, _ in iq])
    labels = ''.join(label for _, label in tagged)
    return all(x != y for x, y in zip(labels, labels[1:])), labels


if __name__ == '__main__':
    J = int(argv[1]) if len(argv) > 1 else 20
    qs = gamma_polynomials(J)
    for j in range(2, J):
        p = [(-1)**r * a for r, a in enumerate(qs[j])]
        q = [(-1)**r * a for r, a in enumerate(qs[j + 1])]
        ok, labels = interlaces(p, q)
        print(j, j + 1, ok, labels)
        assert ok
