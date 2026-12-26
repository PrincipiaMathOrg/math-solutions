"""Exact sign certificate for the small widths in Over.tex.

Use Python 3.10+ with assertions enabled. No external files or packages.
The finite checks certify all N >= M, using the annihilator in the note.
"""
from collections import Counter

LIMIT = 49
EXTRA = 12  # redundant checks after the annihilator, not a width cutoff


def shifts(m):
    """Odd parts of 3,...,m in decreasing order, with multiplicity."""
    return sorted((k // (k & -k) for k in range(3, m + 1)), reverse=True)


def offsets(m, e):
    return range(m * (m + e) % 2, m + 1, 2)


def multiply(a, k, numerator=True):
    """Multiply by (1+q^k)/(1-q^k), or just divide by 1-q^k."""
    b = a.copy()
    if numerator:
        for i in range(k, len(b)):
            b[i] += b[i-k] + a[i-k]
    else:
        for i in range(k, len(b)):
            b[i] += b[i-k]
    return b


def central_rows():
    size = {m: sum(shifts(m)) + EXTRA for m in range(3, LIMIT + 1)}
    rows = {(m, e, s): [0] * size[m] for m in size for e in (0, 1)
            for s in offsets(m, e)}
    top = max((m * (m + 1 + 2*(length - 1)) + m)//2 + 1
              for m, length in size.items())
    base = [1, -2, 1] + [0] * (top - 2)
    for u in range(LIMIT//2 + 1):
        if u == 0:
            p = base
        else:
            # Before this step base is (1-q)^2 B_{u-1}.
            p = [2*x for x in multiply(base, u, numerator=False)]
            base = multiply(base, u)
        for v in range(1, LIMIT - u + 1):
            # p is now (1-q)^2 A_u B_v.
            p = multiply(p, v)
            m = u + v
            if m < 3 or u > v:
                continue
            step = m - 2*u
            for e in (0, 1):
                for s in offsets(m, e):
                    a = rows[m, e, s]
                    z = ((m + e)*step + s)//2 + 1 - u
                    assert z >= 3-u or step == 0
                    if z < 0:
                        assert step == 0
                        continue
                    assert z + (len(a)-1)*step <= top
                    sign = 1 if u % 2 else -1
                    for i in range(len(a)):
                        a[i] += sign * p[z + i*step]
    return rows


def certify(rows):
    counts = Counter()
    for (m, e, s), a in rows.items():
        for h in shifts(m):
            assert len(a) >= h + EXTRA
            assert min(a[:h]) > 0, (m, e, s, h)
            counts['positive'] += h
            a = [x-y for x, y in zip(a[h:], a)]
        assert a == [0] * EXTRA, (m, e, s, a)
        counts['zero'] += len(a)
    return counts


def independent_check(rows):
    """Direct recursion from the largest part, without rational series."""
    nmax = LIMIT + 11
    previous = [[1] for _ in range(nmax + 1)]
    checks = 0
    for m in range(1, LIMIT + 1):
        current = [[1]]
        for n in range(1, nmax + 1):
            # G(m,n) = G(m,n-1) + q^n (G(m-1,n) + G(m-1,n-1)).
            a = current[-1] + [0]*m
            for b in (previous[n], previous[n-1]):
                for k, value in enumerate(b):
                    a[n + k] += value
            current.append(a)
            assert len(a) == m*n + 1
            if n < m:
                continue
            peak = a.index(max(a))
            assert all(x < y for x, y in zip(a[:peak], a[1:peak+1]))
            last = len(a) - 1 - a[::-1].index(a[peak])
            assert a[peak:last+1] == [a[peak]] * (last-peak+1)
            assert m == 1 or last - peak <= 1
            assert all(x > y for x, y in zip(a[last:], a[last+1:]))
            if m >= 3 and n <= m + 11:
                i, e = divmod(n-m, 2)
                for s in offsets(m, e):
                    w = (m*n + s)//2
                    assert 2*a[w]-a[w-1]-a[w+1] == rows[m, e, s][i]
                    checks += 1
        previous = current
    return checks


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O or PYTHONOPTIMIZE.')
    table = central_rows()
    results = certify(table)
    cross = independent_check(table)
    assert len(table) == 1292 and cross == 6*len(table)
    print('Widths 3..49. Both parities. All central offsets 0 <= s <= M.')
    print('Sequences:', len(table))
    print('Strictly positive initial values:', results['positive'])
    print('Redundant terminal zeros:', results['zero'])
    print('Independent second differences matched:', cross)
