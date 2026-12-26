"""Exact certificate for the small weight and small area theorems.

Run with Python 3.11+ and the standard library. No heuristic pruning.
"""
from itertools import combinations_with_replacement, groupby
from math import factorial, isqrt, prod

WEIGHT = 325
AREA = 625
DEGREE = 25  # triangular(26) > 325 and 26**2 > 625
ZERO = (0,) * (DEGREE + 1)
EMPTY = (1,) + ZERO[1:]
FACT = tuple(factorial(i) for i in range(DEGREE + 1))


def check(ok, *where):
    if not ok:
        raise ArithmeticError(where)


def profiles(max_side=WEIGHT):
    # The entry for a weight w contains the coefficients of (1+x)^r
    # summed over partitions with r distinct sizes, padded with zeros.
    # Only the previous and current values of the longer side are needed.
    base = [EMPTY] + [ZERO] * AREA
    old = [base]
    states = 0
    exceptions = {}
    for n in range(1, max_side+1):
        new = [base]
        for m in range(1, n + 1):
            # At m=n use transposition to obtain the n by (n-1) box.
            b = old[m] if m < n else new[m-1]
            c, d = new[m-1], old[m-1]
            cap = m*n if m*n <= AREA else WEIGHT
            # If w<n the new part size cannot occur. Its profile has
            # already been checked in the preceding (possibly transposed) box.
            current = b[:n]
            for w in range(n, cap + 1):
                x, y, z = b[w], c[w-n], d[w-n]
                top = min(m, (isqrt(8*w+1)-1)//2)
                h = (x[0]+y[0],) + tuple(x[j]+y[j]+z[j-1] for j in range(1, top+1))
                current.append(h + ZERO[len(h):])
                states += 1
                check(h[0] > 0, m, n, w)
                defects = [j for j in range(1, top)
                           if j*h[j]**2 < (j+1)*h[j-1]*h[j+1]]
                if defects:
                    check(m == n and 5 <= m <= DEGREE and 2*w == m*(m+1),
                          m, n, w, defects)
                    check(defects == [m-1] and h[m] == 1 and h[m-1] == m, m, h)
                    exceptions[m] = tuple(FACT[i]*v for i, v in enumerate(h))
            current += [ZERO]*(AREA-cap)
            check(len(current) == AREA+1, n, m)
            new.append(current)
        old = new
    check(sorted(exceptions) == list(range(5, DEGREE+1)), sorted(exceptions))
    print('Profiles computed:', states)
    print('Exactly 21 log-concavity exceptions, square staircases of sides 5 to 25.')
    return exceptions


def partitions(n, largest, length):
    """Positive central coordinates up to simultaneous permutation."""
    if n == 0:
        yield ()
    elif length > 0:
        for j in range(min(n, largest), 0, -1):
            for p in partitions(n-j, j, length-1):
                yield (j,) + p


def steps(center, total):
    """All integral displacements, sorted within equal-coordinate blocks."""
    blocks = [(x, len(list(run))) for x, run in groupby(center)]

    def visit(i, residual, step):
        if i == len(blocks):
            if residual == 0:
                yield step
            return
        x, count = blocks[i]
        rem = sum(u*v for u, v in blocks[i+1:])
        for block in combinations_with_replacement(range(-x, x+1), count):
            left = residual - sum(block)
            if abs(left) <= rem:
                yield from visit(i+1, left, step+block)
    yield from visit(0, total, ())


def coeff(g, point):
    den = prod(FACT[x] for x in point)
    value, remainder = divmod(g[sum(point)], den)
    check(remainder == 0, point)
    return value


def exclude(g, dimension):
    # Only a final step to degree m can violate log-concavity. Hence
    # a valley would have three consecutive degrees m-2s,m-s,m.
    m = len(g)-1
    count = 0
    for s in range(1, m//2+1):
        for center in partitions(m-s, m-s, dimension):
            middle = coeff(g, center)
            for step in steps(center, s):
                count += 1
                end = tuple(x+y for x, y in zip(center, step))
                if coeff(g, end) <= middle:
                    continue
                start = tuple(x-y for x, y in zip(center, step))
                check(coeff(g, start) <= middle, m, center, step)
    return count


def main():
    exc = profiles()
    a = sum(exclude(exc[m], m) for m in range(5, 15))
    b = sum(exclude(exc[m], 2) for m in range(15, 25))
    print('Final triples checked up to symmetry:', a, 'unrestricted and', b, 'planar.')
    for m in range(15, 26):
        j, k = (2, 2) if m <= 16 else (1, 4) if m <= 18 else (2, 3)
        values = [coeff(exc[m], (m-1-j-k-i, j+i, k+i)) for i in (-1, 0, 1)]
        check(values[0] > values[1] < values[2], m, values)
        if m == 15:
            check(values == [95004, 90090, 100100], values)
            print('Four or more colors:', values)
    values = [coeff(exc[25], (21-i, 3+2*i)) for i in (-1, 0, 1)]
    check(values == [63112, 50600, 53130], values)
    print('Three colors:', values)
    print('All finite checks passed.')


if __name__ == '__main__':
    main()
