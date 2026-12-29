"""Exact small checks for MissingCoefficients. Standard library, Python 3.10+."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def check(ok, *details):
    if not ok:
        raise ArithmeticError(details)


def times(a, b):
    z = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            z[i+j] += x*y
    return z


def power(a, n):
    v = [1]
    for _ in range(n):
        v = times(v, a)
    return v


def rank(rows):
    basis = {}
    for row in rows:
        v = list(map(Q, row))
        for i in range(len(v)):
            z = v[i]
            if z == 0:
                continue
            if i not in basis:
                basis[i] = [x/z for x in v]
                break
            v = [x-z*y for x, y in zip(v, basis[i])]
    return len(basis)


def data(mults):
    # Keys b represent roots 1/b. Compute R by the logarithmic derivative.
    s = len(mults)
    poly, q, r = [1], [1], [0]*(s+1)
    for b, m in mults.items():
        check(m >= 1 and b != 0)
        poly = times(poly, power([1, -b], m))
        q = times(q, [1, -b])
        term = [0, -m*b]
        for c in mults:
            if c != b:
                term = times(term, [1, -c])
        r = [x+y for x, y in zip(r, term)]
    n = len(poly)-1
    check(r[s] == n*q[s] and q[0] == 1)
    return poly, q, r


def transfer(q, r, j, start, end):
    # V_t(j) from the recurrence, going forward and backward.
    s = len(q)-1
    rows = {k: [Q(i == k) for i in range(s)] for k in range(s)}
    for k in [*range(s, end+1), *range(-1, start-1, -1)]:
        z = j+k if k >= s else j+k+s
        coeff = [(z-h)*q[h]-r[h] for h in range(s+1)]
        pivot = z-j-k
        check(coeff[pivot] != 0)
        rows[k] = [-sum(c*rows[z-j-h][i] for h, c in enumerate(coeff) if h != pivot)
                   /coeff[pivot] for i in range(s)]
    return rows


def test_transfer(mults):
    poly, q, r = data(mults)
    n, s = len(poly)-1, len(q)-1
    for j in range(n+1):
        state = (poly+[0]*s)[j:j+s]
        rows = transfer(q, r, j, -j, n-j)
        for t in range(-j, n-j+1):
            check(sum(a*b for a, b in zip(rows[t], state)) == poly[j+t], mults, j, t)

    def integral(b, j):
        return sum(a*Q(b)**(j-l)/(l-j) for l, a in enumerate(poly))

    # Negative starts avoid the poles. Restore the common column factors
    # in (2) by using the integrals directly.
    for j in (-87, -59):
        rows = transfer(q, r, j, -4, 50)
        for b in mults:
            state = [integral(b, j+t) for t in range(s)]
            for t in (-4, -1, 0, s, 9, 20, 50):
                check(sum(a*x for a, x in zip(rows[t], state)) == integral(b, j+t))
    # Compute r directly by residues of U, grouping rational roots by modulus.
    dim = 0
    for size in sorted(set(map(abs, mults))):
        dim += rank([[Q(b)**(-k) for k, c in enumerate(poly) if c]
                     for b in mults if abs(b) == size])
    # L=10 here works with p=11. Numerical specialization is only a check.
    for offsets in combinations(range(0, 51, 10), dim):
        check(rank(rows[h] for h in offsets) == dim, mults, offsets)
    check(rank(rows[h] for h in range(-4, 51, 2)) == dim)
    return dim


def residue_tests():
    # Negative cube roots, and then the four fourth roots of unity.
    families = {}
    cases = 0
    for a, c in product(range(18), repeat=2):
        f = times(power([1, 1], a), power([1, 0, 0, 1], c))
        occ = {j % 3 for j, v in enumerate(f) if v}
        check(occ == set(range(min(3, a+1))))
        cases += 1
    for a, b, c in product(range(15), repeat=3):
        # A={1,-1,i,-i}, B=4, C=(4-1)*binom(3,2)=9.
        v = (a, b, c, c)
        signature = tuple(x-y if abs(x-y) <= 9 else None for x in v for y in v)
        f = times(times(power([1, -1], a), power([1, 1], b)), power([1, 0, 1], c))
        occ = {j % 4 for j, x in enumerate(f) if x}
        check(families.setdefault(signature, occ) == occ, v, occ)
        cases += 1
    print('Residue tests:', cases, 'fourth-root patterns:', len(families))


def slices():
    # Direct expansion of F=(1-X^2)+Y(1+X^2)+Z(1-X^2)^2.
    f = {(0, 0, 0): 1, (2, 0, 0): -1, (0, 1, 0): 1, (2, 1, 0): 1,
         (0, 0, 1): 1, (2, 0, 1): -2, (4, 0, 1): 1}
    p = {(0, 0, 0): 1}
    for m in range(1, 23):
        result = {}
        for (x, y, z), v in p.items():
            for (i, j, k), w in f.items():
                key = (x+i, y+j, z+k)
                result[key] = result.get(key, 0)+v*w
        p = {key: v for key, v in result.items() if v}
        expected = {}
        degree_sum = 0
        for k in range(m+1):
            for j in range(m-k+1):
                h = m-j-k
                row = times(power([1, -1], h+2*k), power([1, 1], j))
                degree_sum += len(row)-1
                factor = comb(m, k)*comb(m-k, j)
                for i, val in enumerate(row):
                    if val:
                        expected[2*i, j, k] = val*factor
        check(p == expected)
        check(degree_sum == 4*comb(m+2, 3))
    print('Three layers, g=2, through M=22: size at 22 =', len(p))


if __name__ == '__main__':
    examples = [{1: 8}, {1: 5, -1: 5}, {1: 2, -1: 11}, {1: 2, -1: 3, 2: 5},
                {1: 4, -1: 4, 2: 2, -2: 2}, {1: 4, -1: 7, 2: 2, -2: 3}]
    dims = [test_transfer(m) for m in examples]
    check(dims == [1, 1, 2, 3, 2, 4])
    print('Recurrence, integral solutions and sampled ranks:', dims)
    residue_tests()
    slices()
