"""Small exact examples for Finite positivity and powers of a quadratic."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

if not __debug__:
    raise SystemExit("Run without -O.")


def multiply(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def determinant(rows):
    if not rows:
        return 1
    return sum((-1)**i * v * determinant([r[:i]+r[i+1:] for r in rows[1:]])
               for i, v in enumerate(rows[0]) if v)


def null_vector(rows, size):
    """Cofactors of a row basis, or None unless the nullity is one."""
    for basis in combinations(rows, size-1):
        v = [(-1)**i * determinant([r[:i]+r[i+1:] for r in basis])
             for i in range(size)]
        if any(v):
            return v if not any(dot(r, v) for r in rows) else None
    return None


def normalize(v):
    if min(v) < 0 < max(v) or not any(v):
        return None
    return tuple(Q(x, sum(v)) for x in v)


def recurrence(d, n):
    s = len(d)-1
    assert d[0] == 1 and n >= s
    a = [[int(i == j) for j in range(s)] for i in range(s)]
    for _ in range(s, n):
        a.append([-sum(d[j]*a[-j][k] for j in range(1, s+1)) for k in range(s)])
    return a


def coordinate_rays(d, n):
    """Intersect s-1 active faces in initial-value coordinates."""
    s = len(d)-1
    a = recurrence(d, n)
    rays = set()
    for rows in combinations(a, s-1):
        x = null_vector(rows, s)
        if x:
            v = normalize([dot(r, x) for r in a])
            if v is not None:
                rays.add(v)
    return rays


def support_rays(d, n):
    """Use the separate band matrix and the supports from Theorem 3."""
    s = len(d)-1
    m = [[d[k-i] if 0 <= k-i <= s else 0 for i in range(1, n+1)]
         for k in range(s+1, n+1)]
    rays = set()
    for l in range(1, n-s+2):
        for support in combinations(range(n), l):
            rows = [[r[i] for i in support] for r in m]
            y = null_vector(rows, l)
            if not y or not all(y):
                continue
            v = [0]*n
            for j, t in zip(support, y):
                v[j] = t
            v = normalize(v)
            if v is not None:
                rays.add(v)
    return rays


c = Q(11, 10)
p = [1, -c, 1]
p2 = multiply(p, p)
witness = multiply(p2, [1, Q(23, 10), Q(23, 10), 1])
assert witness[:4] == [1, Q(1, 10), Q(9, 20), Q(1123, 1000)]
assert witness == witness[::-1] and min(witness) > 0
assert (3 + c*c)/(2*c) < 2*c
assert multiply(p, [1,c,c*c-1]) == [1,0,0,2*c-c**3,c*c-1]
t = [1, 2*c, 3*c*c-2, 4*c**3-6*c]
assert multiply(p2, t)[:4] == [1,0,0,0]
assert multiply(p2, t)[-1] == -Q(319,250)
print("Rational counterexample: weak degrees 4 and 7; last truncation coefficient", t[-1])

blocks = 0
for h in range(1, 16):
    for numerator in range(1, 9):
        c = Q(numerator, 8*h)
        b = [1]
        for _ in range(h):
            b = multiply(b, [1,-c,1])
        assert min(multiply(b, [1, h*c])) >= 0
        blocks += 1
print("Degree-one reciprocal witnesses:", blocks)

count = 0
for s in range(1, 9):
    for inner in product([0,1], repeat=s-1):
        d = [1,*inner,1]
        support = [i for i,v in enumerate(d) if v]
        b = max(y-x for x,y in zip(support,support[1:]))
        assert min(multiply(d, [1]*b)) > 0
        for n in range(s, 2*s+1):
            cols = [sum(d[k-i] for k in range(s+1,n+1) if 0<=k-i<=s)
                    for i in range(1,s+1)]
            assert (min(cols)>0) == (n >= s+b)
            if min(cols)==0:
                v = [r[cols.index(0)] for r in recurrence(d,n)]
                assert min(v) >= 0 and max(v)>0
            count += 1
print("Sparse support tests:", count)

count = 0
for s in range(1, 8):
    d = [comb(s,i) for i in range(s+1)]
    w = d[::-1]
    e = [Q(i+1, i+3) for i in range(s+1)]
    E = dot(e,w)
    a = recurrence(d,s+1)
    for i in range(s+1):
        g = [-v for v in e]
        g[i] += E/w[i]
        assert dot(w,g) == 0
        assert [dot(r,g[:s]) for r in a] == g
        assert all(x>=-v for x,v in zip(g,e))
        count += 1
print("Nonuniform-error simplex vertices:", count)

rays = cases = 0
for d in ([1,-1,1], [1,0,0,1], [1,-3,3,-1], [1,2,-1], p2, [1,2,3,1]):
    s = len(d)-1
    for n in range(s,s+5):
        r = coordinate_rays(d,n)
        assert r == support_rays(d,n)
        if d == p2:
            assert bool(r) == (n<8)
        if d == [1,-1,1]:
            assert bool(r) == (n<5)
        rays += len(r)
        cases += 1
print("Tail cones:", cases, "rays in the two enumerations:", rays)
