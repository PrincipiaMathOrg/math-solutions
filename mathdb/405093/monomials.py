"""Independent verification of the coherent-path Schur-cone certificate.

All polynomial arithmetic is in ordinary x,y monomials. Conversion to
Schur polynomials h_a(x,y)*(xy)^b occurs only after matrix multiplication.
This does not import or reuse schur.py.
"""


def clean(p):
    return {k: v for k, v in p.items() if v}


def add(*ps):
    out = {}
    for p in ps:
        for k, v in p.items():
            out[k] = out.get(k, 0)+v
    return clean(out)


def scale(c, p):
    return clean({k: c*v for k, v in p.items()})


def mul(p, q):
    out = {}
    for (i, j), a in p.items():
        for (k, l), b in q.items():
            key = i+k, j+l
            out[key] = out.get(key, 0)+a*b
    return clean(out)


def dot(a, b):
    return add(*(mul(x, y) for x, y in zip(a, b)))


def mv(A, v):
    return [dot(row, v) for row in A]


def to_schur(p):
    assert all(p.get((j, i), 0) == c for (i, j), c in p.items())
    out = {}
    top = max((sum(k) for k in p), default=0)
    for d in range(top+1):
        for b in range(d//2+1):
            a = d-2*b
            c = p.get((a+b, b), 0)
            if b:
                c -= p.get((a+b+1, b-1), 0)
            if c:
                out[a, b] = c
    assert from_schur(out) == p
    return out


def from_schur(p):
    out = {}
    for (a, b), c in p.items():
        for j in range(a+1):
            key = a-j+b, j+b
            out[key] = out.get(key, 0)+c
    return clean(out)


one = {(0, 0): 1}
zero = {}
s = {(1, 0): 1, (0, 1): 1}
t = {(1, 1): 1}
w = add(one, s, t)
N = [
    [add(scale(2, s), scale(4, t)), add(s, scale(4, t)),
     add(mul(s, s), scale(-2, t), scale(2, mul(s, t))), t],
    [t, add(scale(2, s), scale(3, t)), mul(t, w), add(s, t)],
    [add(one, s, scale(2, t)), add(scale(-1, one), t),
     add(s, t), scale(-1, one)],
    [mul(t, w), mul(s, w), scale(2, mul(t, w)), add(s, t)],
]
S = [scale(4, one), zero, scale(2, one), t]
outrow = [add(scale(4, one), scale(2, s), t),
          add(scale(8, one), scale(2, s)),
          add(scale(4, s), scale(4, t)), scale(4, one)]
Z = [zero, add(s, t), scale(-1, one), zero]
generators = [[one if i == j else zero for i in range(4)]
              for j in range(4)] + [Z]


def schur_positive(p):
    return all(c >= 0 for c in to_schur(p).values())


def check_base():
    v = S
    for r in range(5):
        assert all(schur_positive(p) for p in v)
        assert to_schur(v[3 if r % 2 == 0 else 0])[(0, (3*r+2)//2)] == 1
        print('base N^r S', r, 'Schur-positive', flush=True)
        v = mv(N, v)


def check_generators():
    for j, g in enumerate(generators):
        v = g
        for _ in range(5):
            v = mv(N, v)
        u = to_schur(v[2])
        neg = {k: -c for k, c in u.items() if c < 0}
        p = from_schur(neg)
        residual = [add(a, scale(-1, mul(p, z)))
                    for a, z in zip(v, Z)]
        schurs = [to_schur(a) for a in residual]
        assert all(c >= 0 for a in schurs for c in a.values())
        assert all(add(a, mul(p, z)) == b
                   for a, z, b in zip(residual, Z, v))
        if j == 0:
            assert schurs[3][0, 8] == 1
        if j == 3:
            assert schurs[0][0, 7] == 1
        print('generator', j+1, 'negative-U multiplier', sorted(neg.items()),
              'residual terms', [len(a) for a in schurs],
              'residual min', [min(a.values(), default=0) for a in schurs],
              flush=True)
        assert schur_positive(dot(outrow, g))
    assert dot(outrow, Z) == mul(add(scale(4, one), scale(2, s)), add(s, t))
    print('output row positive on every generator; Z identity exact', flush=True)


def check_direct_recurrence():
    def uadd(a, b):
        return [(a[i] if i < len(a) else 0)+(b[i] if i < len(b) else 0)
                for i in range(max(len(a), len(b)))]

    def umul(a, b):
        c = [0]*(len(a)+len(b)-1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i+j] += x*y
        return c

    b, q = [2], [0, 1]
    v = S
    for m in range(12):
        f = uadd(umul([2, 1], b), [2*x for x in q])
        direct = clean({(i, j): a*c for i, a in enumerate(f)
                        for j, c in enumerate(f)})
        assert dot(outrow, v) == direct
        schur = to_schur(direct)
        assert all(c >= 0 for c in schur.values())
        for k in range(1, len(f)-1):
            assert schur.get((0, k), 0) == f[k]**2-f[k-1]*f[k+1]
        v = [add(a, c) for a, c in zip(v, mv(N, v))]
        b, q = (uadd(umul([1, 2], b), umul([0, 1], q)),
                uadd(umul([0, 1, 1], b), umul([1, 1], q)))
    print('tensor/output identity and diagonal Schur/LC identity: m=0..11',
          flush=True)


if __name__ == '__main__':
    check_base()
    check_generators()
    check_direct_recurrence()
    print('CERTIFICATE VERIFIED WITH INTEGER MONOMIAL ARITHMETIC')

