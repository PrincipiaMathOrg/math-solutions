"""Newton certificates for the bivariate positivity thresholds k=3,4.
The degree and validity intervals used here are proved in CycleCut, Section 7.
"""
from collections import Counter
from functools import lru_cache
from cycle_queue import queue, steps, require


def leading(k, limit, rmax):
    """Top degree only. Keep the exponent of X and the ordered path lengths."""
    @lru_cache(None)
    def moves(w):
        return [(v, x, sign) for v, x, y, sign in steps(w, k, True) if x+y == 1]

    layer = {((), 0): 1}
    out = {}
    for n in range(1, limit+1):
        new = Counter()
        for (w, r), c in layer.items():
            if not c:
                continue
            for v, x, sign in moves(w):
                if len(v) <= limit-n and r+x <= rmax:
                    new[v, r+x] += sign*c
        layer = new
        out[n] = {r: -c for (v, r), c in layer.items() if not v}
    moves.cache_clear()
    steps.cache_clear()
    return out


def differences(k, r, start):
    require(r > k and start > (k-1)*r)
    degree = (k-1)*(r-2)
    table = leading(k, start+degree, r)
    row = [table[n].get(r, 0) for n in range(start, start+degree+1)]
    values = []
    while row:
        values.append(row[0])
        row = [b-a for a, b in zip(row, row[1:])]
    require(len(values) == degree+1 and max(values) < 0, 'signs', k, r, start, values)
    print('Differences at', (k, r, start), values)
    return values


def main():
    for k, last in [(3, 14), (4, 23)]:
        d = queue(k, last)
        top = leading(k, last, last)
        for n in range(k, last+1):
            require(all(top[n].get(r, 0) == d[n].get((r, n-r), 0) for r in range(1, n)))
            if n < last:
                require(all(t > 0 for t in d[n].values()), 'early negative', n, k)
        print('First bivariate failures at k =', k, 'n =', last,
              sorted((r, e, c) for (r, e), c in d[last].items() if c < 0))
        require(any(t < 0 for t in d[last].values()))
    require(d[23][13, 10] == -19229778 and d[23][14, 9] == -11324931)
    a = differences(3, 5, 15)
    require(a == [-560, -1681, -1249, -523, -131, -18, -1])
    b = differences(4, 8, 40)
    require(b[0] == -1651658063744871 and b[-1] == -176120)
    short = leading(4, 39, 13)
    values = [short[n][13] for n in range(23, 40)]
    require(max(values) == -19229778, 'bridge', values)
    print('Degree n, k=4, r=13, n=23..39:', values)
    print('With the polynomial theorem these cover all larger n for both cutoffs.')


if __name__ == '__main__':
    main()
