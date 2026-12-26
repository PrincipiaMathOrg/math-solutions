"""Check the change of variables, beta derivatives and root table in Blades.

Only the printed decimal limit probabilities use floating-point arithmetic.
All counts and tests are exact. No result in the note needs a finite check.
"""
from collections import defaultdict
from fractions import Fraction as F
from math import atan2, comb, log, pi

from compute import gamma_polynomials
from roots import sturm, variations, positive_roots
from interlace import interlaces


def polynomials(a, b, last):
    """Generate C_j as dictionaries keyed by (t-degree, u-degree)."""
    c = {(0, 0): 1}
    for j in range(last + 1):
        yield c
        nxt = defaultdict(int)
        for (m, k), v in c.items():
            if m:
                nxt[m - 1, k] += m*v
            nxt[m, k] += (a-b)*v
            nxt[m + 1, k] -= (a+b+m)*v
            nxt[m, k + 1] += (2*j+1-m)*v
            nxt[m + 1, k + 1] -= (a-b)*v
            nxt[m + 2, k + 1] += (a+b+m-2*j-1)*v
        c = {k: v for k, v in nxt.items() if v}


def at(x, coefficients):
    y = 0
    for v in reversed(coefficients):
        y = x*y + v
    return y


def var_at(chain, x):
    return variations([1 if y > 0 else -1 for p in chain if (y := at(x, p))])


def verify_beta():
    for a, b in [(1, 1), (F(1, 2), 1), (F(1, 5), F(3, 4)), (1, F(1, 8))]:
        for j, c in enumerate(polynomials(a, b, 12)):
            for t in (F(-9, 10), F(-1, 2), 0, F(1, 3), F(17, 20)):
                coeff = [0]*(j+1)
                for (m, k), v in c.items():
                    coeff[k] += v*t**m
                assert coeff[-1] and at(1, coeff) and at(-1, coeff)
                chain = sturm(coeff)
                assert len(chain[-1]) == 1
                assert var_at(chain, -1) - var_at(chain, 1) == j
    print('Beta specializations: 4 parameter pairs, 5 levels, degrees 0..12.')


def L(j, q):
    result = [0]*(j+1)
    for r, qr in enumerate(q):
        for i in range(r+1):
            result[j-2*i] += qr*comb(r, i)*(-1)**i
    return result


def compare(qs):
    for j, c in enumerate(polynomials(1, 1, 35)):
        l = L(j, qs[j])
        assert l == [c.get((0, k), 0) for k in range(j+1)]
        assert l[-1] == sum(qs[j])
        assert at(1, l) == 1 and at(-1, l) == (-1)**j
    print('C_j(0,u) and transformed Q_j agree through j=35.')


def weighted(qs):
    """Insert the largest label in one of the 2j+1 child positions."""
    counts = {(1, 0): 1}
    previous = {}
    weights = (F(1, 10), F(1, 2), F(1), F(2), F(10))
    for j in range(21):
        nxt = defaultdict(int)
        for (l, r), count in counts.items():
            unary = j+1-l-r
            # Leaf, unary parent, or already branching parent.
            nxt[l, r] += l*count
            if unary:
                nxt[l+1, r+1] += 2*unary*count
            if l+2*r-1:
                nxt[l+1, r] += (l+2*r-1)*count
        for w in weights:
            p = [0]*(j//2+1)
            for (l, r), count in counts.items():
                p[r] += count*w**l
            if w == 1:
                assert p == qs[j]
            # Use an integral positive multiple of F_j(w,-t).
            p = [int((-1)**r*w.denominator**(j+1)*v) for r, v in enumerate(p)]
            if j >= 2:
                n, seq = positive_roots(p)
                assert n == j//2 and len(seq[-1]) == 1
                if j >= 3:
                    ok, tags = interlaces(previous[w], p)
                    assert ok and tags[0] == 'q'
            previous[w] = p
        counts = nxt
    print('Leaf weights 1/10, 1/2, 1, 2, 10: exact roots and interlacing through j=20.')


def tail_table(qs):
    xs = [F(1, 4), F(1, 2), F(3, 4), F(9, 10)]
    columns = []
    for x in xs:
        signs = []
        a, b = x.numerator, x.denominator
        for j, q in enumerate(qs):
            # a^j Q_j(1-b^2/a^2) = b^j L_j(a/b).
            y = sum(qr*a**(j-2*r)*(a*a-b*b)**r for r, qr in enumerate(q))
            assert y
            signs.append(1 if y > 0 else -1)
        columns.append(signs)
    print('N_j(x) for x =', *xs)
    for j in (10, 20, 50, 100, 200):
        print(j, *(variations(s[:j+1]) for s in columns))
    def tail(x):
        A = ((1+x)*log(1+x) - (1-x)*log(1-x) - 2*x*log(x))/2
        return atan2(pi*(1-x)/2, A)/pi
    print('Limit proportions', *('%.6f' % tail(float(x)) for x in xs))


if __name__ == '__main__':
    qs = gamma_polynomials(200)
    compare(qs)
    verify_beta()
    weighted(qs)
    tail_table(qs)
