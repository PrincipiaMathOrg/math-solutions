"""Check the complete census transcripts, with independent integer polynomials.

Build the two C++17 programs as described in the README, then run
python check_lcc.py primary144.txt secondary116.txt
The only local dependency is check_growth.py.
"""
from collections import Counter
from functools import cache
from math import comb, gcd
from pathlib import Path
from sys import argv

from check_growth import multiply, phi, prime, require


def degrees(D):
    tot = list(range(2*D*D+1))
    for i in range(2, len(tot)):
        if tot[i] == i:
            for j in range(i, len(tot), i):
                tot[j] -= tot[j]//i
    return {n: d for n, d in enumerate(tot) if n >= 4 and d <= D and d < n-1}


def ramanujan(n, j):
    # Sum over divisors, rather than the ratio formula in the search.
    def mu(k):
        value = 1
        p = 2
        while p*p <= k:
            if k % p == 0:
                k //= p
                value = -value
                if k % p == 0:
                    return 0
            p += 1
        return value if k == 1 else -value
    return sum(h*mu(n//h) for h in range(1, gcd(n, j)+1)
               if n % h == 0 and j % h == 0)


def bounds(D, deg):
    partitions = [1]+[0]*(D//2)
    for w in range(1, D//2+1):
        for j in range(w, D//2+1):
            partitions[j] += partitions[j-w]
    multisets = [1]+[0]*D
    for n, d in deg.items():
        for j in range(d, D+1):
            multisets[j] += multisets[j-d]
        a = phi(n)
        require(len(a) == d+1 and a == a[::-1] and a[0] == 1, "row", n)
        require(all(abs(a[j]) <= partitions[j] for j in range(d//2+1)),
                "partition bound", n)
        require(sum(map(abs, a)) <= 3**(d//2), "norm", n)
        w = next(j for j in range(1, d+1) if a[j])
        require(abs(a[w]) == 1 and all(not x or j % w == 0
                for j, x in enumerate(a)), "support", n)
        # Check the logarithmic derivative after full exact long division.
        s = [0] + [-ramanujan(n, j) for j in range(1, D//2+1)]
        for j in range(1, D//2+1):
            require(abs(s[j]) <= d and (j % w == 0 or s[j] == 0), "sum", n, j)
            rhs = sum(s[i]*a[j-i] for i in range(max(1, j-d), j+1))
            require(rhs == (j*a[j] if j <= d else 0), "derivative", n, j)
    require(sum(multisets) < 2**63 and D*3**(D//2) < 2**127, "word bounds")
    require(comb(D, 12) < 2**60 and D**2*partitions[-1] < 2**127,
            "prefix bounds")
    if D == 144:
        require((len(deg), sum(multisets), partitions[-1]) ==
                (255, 6144347328022, 5392783), "universe")
    print("degree bound", D, "factors", len(deg), "all multisets", sum(multisets))


def transcript(path, D, primary, deg):
    lines = Path(path).read_text(encoding="utf-8-sig").splitlines()
    require(lines[0] == f"factors {len(deg)} up to degree {D}", "header")
    hits = {}
    prefixes = {}
    rows = {}
    for s in lines[1:]:
        if s.startswith("HIT "):
            d, st, *ids = map(int, s.split()[1:])
            key = tuple(sorted(ids))
            require(key and key not in hits and st in (0, 1), "duplicate or flag")
            require(1 <= d <= D and sum(deg[n] for n in key) == d, "degree", key)
            hits[key] = (d, st)
        elif s.startswith("prefix "):
            _, j, c = s.split()
            require(int(j) not in prefixes and 0 <= int(c) < 2**63, "prefix")
            prefixes[int(j)] = int(c)
        elif primary:
            if s == "degree tested log_concave strict":
                continue
            d, n, g, st = map(int, s.split())
            require(d not in rows and 0 <= st <= g <= n < 2**63, "counts", d)
            rows[d] = (n, g, st)
        else:
            t, d, n = s.split()
            require(t == "degree" and int(d) not in rows and 0 <= int(n) < 2**63,
                    "secondary row")
            rows[int(d)] = int(n)
    require(set(prefixes) == set(range(1, 13 if primary else 10)), "prefix range")
    require(set(rows) == set(range(24 if primary else 2, D+1, 2)), "degree range")
    counts = Counter(d for d, st in hits.values())
    strict = Counter(d for d, st in hits.values() if st)
    for d in rows:
        if primary:
            require(rows[d][1:] == (counts[d], strict[d]), "class totals", d)
        else:
            require(rows[d] >= counts[d], "secondary total", d)
    return hits


@cache
def polynomial(ids):
    if not ids:
        return (1,)
    return multiply(polynomial(ids[:-1]), phi(ids[-1]))


def check(primary, secondary):
    deg = degrees(144)
    bounds(144, deg)
    a = transcript(primary, 144, True, deg)
    b = transcript(secondary, 116, False, {n: d for n, d in deg.items() if d <= 116})
    require(len(b) == 12 and {k: v for k, v in a.items() if v[0] <= 116} == b,
            "independent searches")
    require(len(a) == 16711 and sum(st for d, st in a.values()) == 8334, "totals")
    require(sum(d <= 128 for d, _ in a.values()) == 559 and
            sum(st for d, st in a.values() if d <= 128) == 191, "through 128")
    print("Both searches agree on all 12 hits through 116.")
    by_linear = Counter()
    for ids, (d, st) in a.items():
        p = polynomial(ids)
        require(len(p) == d+1 and min(p) >= 1 and p == p[::-1], "coefficients", ids)
        require(all(not prime(n) for n in ids), "index", ids)
        curv = [p[i]**2-p[i-1]*p[i+1] for i in range(1, d)]
        require(min(curv) >= 0 and st == int(min(curv) > 0), "curvature", ids)
        by_linear[p[1]] += 1
        if d == 110:
            require([i+1 for i, x in enumerate(curv) if not x] == [1, 109], "ties")
    print("Exact expansions: 16711 log-concave, 8334 strict.")
    require(by_linear == {2: 19, 3: 8566, 4: 7619, 5: 507}, "linear")
    require(min(d for ids, (d, _) in a.items() if polynomial(ids)[1] == 2) == 134,
            "least with linear coefficient two")
    require(not any(st and polynomial(ids)[1] == 2 for ids, (d, st) in a.items()),
            "strict with linear coefficient two")
    base = (4, 9, 25, 30)
    family = {tuple(ids.count(n) for n in base): (degree, strict)
              for ids, (degree, strict) in a.items() if set(ids) <= set(base)}
    require(family == {(10, 12, 1, 4): (144, 0), (9, 9, 2, 4): (144, 1)},
            "four-index minima")
    print("Four-index minima through 144:", sorted(family.items()))
    common = (8,)*4 + (9,)*7
    expected = {0: (4,)*6+common+(16,)*2+(30,)*3, 1: (4,)*5+common+(16,)*3+(30,)*3}
    for strict, least in [(0, 110), (1, 116)]:
        target = {ids: d for ids, (d, st) in a.items() if st >= strict and d <= least}
        require(target == {expected[strict]: least}, "minimizer", least)
        print("Unique minimum", least, "strict" if strict else "weak", *expected[strict])


if __name__ == "__main__":
    if len(argv) != 3:
        raise SystemExit("Usage: python check_lcc.py primary144.txt secondary116.txt")
    check(*argv[1:])
