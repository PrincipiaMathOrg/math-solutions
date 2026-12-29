"""Exact bivariate signed enumeration for minimum cycle length k.
Use ordered open chains and count complete histories from and to the empty list.
No floating-point arithmetic or third-party packages.
"""
from collections import Counter, defaultdict
from csv import DictReader
from functools import lru_cache
from itertools import permutations
from math import factorial
import sys


def require(test, *detail):
    if not test:
        raise ArithmeticError(detail)


@lru_cache(None)
def steps(w, k, prune):
    """Each entry is (new state, increments of r and e, sign)."""
    h = len(w)
    cap = k-1
    triples = []

    def add(v, r, e, sign=1):
        if not prune or v.count(cap) <= 1:
            triples.append((v, r, e, sign))

    for i in range(h+1):
        add(w[:i]+(1,)+w[i:], int(i == h), 0)
    for i in range(h):
        add(w[:i]+(min(cap, w[i]+1),)+w[i+1:], 0, 1)
        add(w[1:i+1]+(min(cap, w[0]+1),)+w[i+1:], int(i == h-1), 0)
        if i > 0:
            add(w[1:i]+(min(cap, w[0]+1+w[i]),)+w[i+1:], 0, 1)
        elif w[0] == cap:
            add(w[1:], 0, 1, -1)
    return triples


def queue(k, limit, prune=True, top=False):
    """Return the normalized polynomial on every size between k and limit."""
    layer = {(): {(0, 0): 1}}
    out = {}
    for n in range(1, limit+1):
        new = defaultdict(Counter)
        for w, poly in layer.items():
            for v, x, y, sign in steps(w, k, prune):
                if len(v) > limit-n or (top and not x+y):
                    continue
                q = new[v]
                for (r, e), c in poly.items():
                    if c:
                        q[r+x, e+y] += sign*c
        layer = new
        if n >= k:
            out[n] = {key: -c for key, c in layer[()].items() if c}
    return out


def direct(limit):
    """Independent scan of all words, using inversions for the sign."""
    out = {}
    for n in range(2, limit+1):
        for k in range(2, n+1):
            out[n, k] = Counter()
        for p in permutations(range(n)):
            if any(i == x for i, x in enumerate(p)):
                continue
            min_length = n
            seen = set()
            for j in range(n):
                size = 0
                while j not in seen:
                    size += 1
                    seen.add(j)
                    j = p[j]
                if size:
                    min_length = min(size, min_length)
            r = sum(v == min(p[i:]) for i, v in enumerate(p))
            e = sum(v > i for i, v in enumerate(p))
            sign = (-1)**(n-1+sum(x > y for i, x in enumerate(p) for y in p[i+1:]))
            for k in range(2, min_length+1):
                out[n, k][r, e] += sign
    return {key: {m: c for m, c in d.items() if c} for key, d in out.items()}


def total(n, k):
    """(n-1)! / (n-k)! times the number of permutations on n-k with cycles < k."""
    a = [1]
    for i in range(1, n-k+1):
        a.append(sum(factorial(i-1)//factorial(i-j-1)*a[i-j-1]
                     for j in range(min(i, k-1))))
    return factorial(n-1)//factorial(n-k)*a[-1]


def check_histogram(file, table):
    by_size = Counter()
    degree = Counter()
    last = Counter()
    with open(file, encoding='utf8') as f:
        for row in DictReader(f):
            n, r, c, m, count = (int(row[t]) for t in ('n', 'r', 'cycles', 'min_cycle', 'count'))
            require(2 <= n <= 14 and 1 <= r < n and c*m <= n and m >= 2 and count > 0)
            by_size[n] += count
            for k in range(2, m+1):
                degree[n, k, r] += (-1)**(c-1)*count
            if n == 14 and m >= 3:
                last[c] += count
    require(by_size[14] == 137811817 and last == {1: 27644437, 2: 42822463,
                                                 3: 16496722, 4: 1318736})
    for (n, k), d in table.items():
        for r in range(1, n):
            require(d.get((r, n-r), 0) == degree[n, k, r], 'histogram', n, k, r)
    print('Independent top-degree histogram agrees for all 91 pairs.')
    print('Cycles 1..4 at n=14,k=3:', [last[c] for c in range(1, 5)])


def main(histogram=None):
    small = direct(8)
    table = {}
    negative = []
    for k in range(2, 15):
        values = queue(k, 14)
        require(values == queue(k, 14, prune=False), 'pruning', k)
        for n, d in values.items():
            table[n, k] = d
            if n <= 8:
                require(d == small[n, k], 'direct', n, k)
            require(sum(d.values()) == total(n, k), 'total', n, k)
            require(all(r >= 1 and e >= 1 and r+e <= n for r, e in d))
            negative.extend((n, k, r, e, c) for (r, e), c in d.items() if c < 0)
        steps.cache_clear()
    require(len(table) == 91)
    require(sorted(negative) == [(14, 3, 6, 8, -1460), (14, 3, 7, 7, -1162)])
    a = [table[14, 3][r, 14-r] for r in range(1, 14)]
    require(a == [1, 25, 218, 686, 281, -1460, -1162, 244, 662, 351, 98, 15, 1])
    require(sum(a) == -40)
    print('All 91 pairs through n=14 agree with the unpruned recurrence and scalar totals.')
    print('All coefficients through n=8 agree with direct enumeration.')
    print('All negatives (n,k,r,e,coefficient):', sorted(negative))
    print('Degree 14 for k=3:', a, 'sum', sum(a))
    if histogram:
        check_histogram(histogram, table)


if __name__ == '__main__':
    require(len(sys.argv) <= 2, 'optional argument: census.csv')
    main(sys.argv[1] if len(sys.argv) > 1 else None)
