"""Exact illustrations for coherent, unrestricted and diagonal-avoiding paths.

No third-party dependencies. Coefficients are in ascending order.
Sturm counts use rational Euclidean division and positive rescaling.
"""
from fractions import Fraction
from math import gcd, lcm, comb, factorial


def trim(p):
    while len(p) > 1 and not p[-1]:
        p.pop()
    return p


def add(a, b):
    return trim([(a[i] if i < len(a) else 0) +
                 (b[i] if i < len(b) else 0)
                 for i in range(max(len(a), len(b)))])


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return trim(c)


def primitive(p):
    p = trim([Fraction(x) for x in p])
    den = lcm(*(x.denominator for x in p))
    p = [int(x*den) for x in p]
    g = gcd(*p)
    return [x//g for x in p] if g else [0]


def rem(a, b):
    a = [Fraction(x) for x in a]
    while len(a) >= len(b) and any(a):
        d = len(a)-len(b)
        c = a[-1]/b[-1]
        for i, x in enumerate(b):
            a[i+d] -= c*x
        trim(a)
    return primitive(a)


def variations(signs):
    signs = [s for s in signs if s]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def sign(x):
    return (x > 0)-(x < 0)


def negative_roots(p):
    s = [primitive(p), primitive([i*p[i] for i in range(1, len(p))])]
    while len(s[-1]) > 1:
        r = [-x for x in rem(s[-2], s[-1])]
        if not any(r):
            break
        s.append(r)
    assert len(s[-1]) == 1 and s[-1][0], "Only squarefree samples are used"
    at_minus_inf = [sign(f[-1])*(-1)**(len(f)-1) for f in s]
    at_zero = [sign(f[0]) for f in s]
    return variations(at_minus_inf)-variations(at_zero)


def coherent():
    T, Q, C = [0, 0, 0, 2, 1], [0, 0, 0, 0, 1], [0, 0, 0, 2, 2]
    b, q = [2], [0, 1]
    for m in range(81):
        f = add(mul([2, 1], b), mul([2], q))
        assert add(add(T, Q), C) == [0]*3 + f
        assert C == mul([0, 0, 0, 1, 1], b)
        assert len(f)-1 == (3*m+3)//2
        assert all(c > 0 for c in f)
        assert all(f[k]**2 > f[k-1]*f[k+1] for k in range(1, len(f)-1))
        if m == 3:
            assert f == [4, 40, 132, 195, 129, 32, 1]
            assert negative_roots(f) == 4
        T, Q, C = (add(mul([0, 1], T), mul([1, 1], add(Q, C))),
                   add(mul([1, 1], Q), mul([0, 1], C)),
                   add(mul([0, 1, 1], T), mul([1, 1], C)))
        b, q = (add(mul([1, 2], b), mul([0, 1], q)),
                add(mul([0, 1, 1], b), mul([1, 1], q)))
    print('Coherent: original and reduced recurrences, d=4..84. F_3 has four real roots.')


def endpoint(n, J):
    def A(i):
        return [Fraction(comb(i-1, j), factorial(j+1)) for j in range(i)]
    p = [0]
    for j in J:
        p = add(p, mul(A(n-j), A(n+j)))
    assert len(p) == 2*n-1
    return primitive(p)


def examples():
    for J in ((0, 2), (1, 3), (0, 1), (1, 2)):
        bad = []
        for n in range(max(J)+1, 23):
            p = endpoint(n, J)
            real = negative_roots(p)
            if real < len(p)-1:
                bad.append((n, len(p)-1-real))
        print('Equal weights', J, '(n, nonreal roots) for n <= 22:', bad)
        assert bool(bad) == (J in ((0, 2), (1, 3)))


def grid(d, avoid):
    # Prefix sums on coordinate lines are the predecessors for a long step.
    D = 2*d-4
    row = [[0]*(D+1) for _ in range(d+1)]
    result = [0]*(D+1)
    for x in range(2, d+1):
        col = [0]*(D+1)
        for y in range(1, d+1):
            if (x, y) == (2, 1):
                v = [1]+[0]*D
            elif avoid and x == y:
                continue
            else:
                v = [0] + [row[y][k]+col[k] for k in range(D)]
            for k, val in enumerate(v):
                row[y][k] += val
                col[k] += val
            if (x, y) in ((d-1, d), (d, d-1)):
                result = add(result, v)
    return result


def splits(m, N):
    for k in range(2, 2*m+1):
        total = square = 0
        for a, b in ((m, m), (m-1, m+1)):
            for h in range(1, k):
                val = comb(k, h)*comb(a-1, h-1)*comb(b-1, k-h-1)
                total += val
                square += val*(2*h-k)**2
        assert total == N[k]
        if k >= 3:
            assert 0 < square < k*total
            assert 2*k*(2*m-k+1)*N[k-1] == k*(k-2)*total + square
    assert [i for i, val in enumerate(N) if val == max(N)] == [4*m//3+1]


def walk_identity(n):
    # G_j indexed by total displacement. Remove the first hit by G_0 B
    # = G_0 (G_0+G_2) - 2 G_1^2, using only polynomial multiplication.
    G = {(0, 0): [1]}
    def get(r, j):
        return G.get((r, abs(j)), [0])
    for r in range(1, 2*n+1):
        for j in range(r % 2, r+1, 2):
            p = [0]
            for l in range(1, r+1):
                p = add(p, add(get(r-l, j-l), get(r-l, j+l)))
            G[r, j] = [0]+p
    B, A = [[1]], [[1]]
    for m in range(1, n+1):
        B.append(grid(m+2, True))
        A.append(grid(m+2, False))
        assert A[m] == add(get(2*m, 0), get(2*m, 2))
        lhs, rhs = [0], [0]
        for j in range(m+1):
            lhs = add(lhs, mul(get(2*j, 0), B[m-j]))
            rhs = add(rhs, mul(get(2*j, 0), A[m-j]))
            if j < m:
                lhs = add(lhs, mul([2], mul(get(2*j+1, 1), get(2*(m-j)-1, 1))))
        assert lhs == rhs
    print('Green function and first-visit identities: m=1..', n)


def paths():
    walk_identity(16)
    checked = 0
    for m in range(2, 51):
        splits(m, grid(m+2, False))
        B = grid(m+2, True)
        cat = comb(2*m, m)//(m+1)
        assert B[-1] == cat and B[-2] == m*cat
        assert B[:2] == [0, 0] and all(x > 0 for x in B[2:])
        for k in range(3, 2*m):
            assert B[k]**2 > B[k-1]*B[k+1]
            checked += 1
    print('All paths: splitting, variance bounds and exact mode for m=2..50.')
    print('No diagonal vertices: top two coefficients and', checked, 'interior comparisons.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so the exact checks execute.')
    coherent()
    examples()
    paths()
