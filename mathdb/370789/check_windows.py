"""Exact finite tests for homogeneous power discrepancies (Python 3.10+).

No packages or IO other than the standard library and console output.
The --figure option emits the TikZ graph of the limiting cubic profiles.
"""
from argparse import ArgumentParser
from bisect import insort
from math import fsum


def require(condition, data):
    if not condition:
        raise ArithmeticError(data)


def extremes(window, q):
    """Star and interval discrepancies, both multiplied by q."""
    n = len(window)
    low = high = 0
    # Before the first jump the discrepancy is zero at zero. Before
    # the jump at x/q the value is j*q - n*x; after it gains q.
    before = 0
    for x in window:
        y = before - n*x
        low = min(low, y)
        before += q
        high = max(high, y+q)
    return max(high, -low), high-low


def brute(raw, q):
    """Direct enumeration of limiting endpoints of half-open arcs.

    Endpoints at and just to the right of a residue are interpreted by
    their limiting physical positions. Useful also for repeated points.
    """
    levels = sorted(set([0, *raw]))
    values = []
    for k in levels:
        values.append(sum(q for t in raw if t < k)-len(raw)*k)
        values.append(sum(q for t in raw if t <= k)-len(raw)*k)
    return max(abs(x) for x in values), max(x-y for x in values for y in values)


def model(n, d, cap):
    """The two continuous-peak predictions, maximized over integer r."""
    q = n**(d-1)
    result = []
    for shift in (0, 1):
        scores = [r*(q-r**d+shift) for r in range(1, cap+1)]
        score = max(scores)
        optimizers = [(0, r) for r, t in enumerate(scores, 1) if t == score]
        result.append((score, optimizers))
    return result


def scan(n, d, cap, rows=None):
    """All consecutive windows l < k <= m <= cap, using exact numerators."""
    q = n**(d-1)
    seq = [k**d % q for k in range(1, cap+1)]
    best = [(-1, []), (-1, [])]
    for l in range(cap):
        window = []
        for m in range(l+1, cap+1):
            insort(window, seq[m-1])
            pair = extremes(window, q)
            if rows is not None:
                rows.append((l, m, pair))
            if d*m**d < q:
                require(pair == tuple((m-l)*(q-m**d+e*(l+1)**d) for e in (0, 1)),
                        ('first turn', n, d, l, m, pair))
            if cap <= 10:
                require(pair == brute(seq[l:m], q), ("jumps", n, d, l, m))
            for i, score in enumerate(pair):
                if score > best[i][0]:
                    best[i] = (score, [(l, m)])
                elif score == best[i][0]:
                    best[i][1].append((l, m))
    return q, best, model(n, d, cap)


def certify(n, d, cap, rows=None):
    """Exhaust all windows using the one-point Lipschitz bound for each norm.

    Each box has all pairs (l,m) in [a,b] x [c,e]. At its center evaluate
    the exact discrepancy numerators by sorting. A displacement by one in
    either endpoint changes either numerator by at most q. Discard a box
    only when both upper bounds are strictly below witnessed values.
    If rows is supplied, retain a margin of one discrepancy unit and
    record candidate windows. Filter them against the final maximum.
    """
    q = n**(d-1)
    seq = [k**d % q for k in range(1, cap+1)]
    prediction = model(n, d, cap)
    margin = q if rows is not None else 0
    witness = set([cap] + [s[1][0][1] for s in prediction])
    best = [max(extremes(sorted(seq[:m]), q)[i] for m in witness)
            for i in range(2)]
    idx = [[], []]
    stack = [(0, cap-1, 1, cap)]
    nodes = evaluated = 0
    while stack:
        a, b, c, e = stack.pop()
        nodes += 1
        if a >= e or (e-a)*q+margin < min(best):
            continue
        i, j = (a+b)//2, (c+e)//2
        # If i>=j then the reference window is empty. Each valid
        # length m-l is at most |i-l|+|j-m| in this case.
        pair = extremes(sorted(seq[i:j]), q) if i < j else (0, 0)
        evaluated += int(i < j)
        radius = (b-i + e-j)*q
        if all(v+radius+margin < best[k] for k, v in enumerate(pair)):
            continue
        if radius == 0:
            if rows is not None:
                rows.append((i, j, pair))
            for k, v in enumerate(pair):
                if v > best[k]:
                    idx[k], best[k] = [], v
                if v == best[k]:
                    idx[k].append((i, j))
        elif b-a >= e-c:
            stack.extend([(a, i, c, e), (i+1, b, c, e)])
        else:
            stack.extend([(a, b, c, j), (a, b, j+1, e)])
    require(all(idx), ("missed maximum", n, d, cap))
    return q, [(v, sorted(row)) for v, row in zip(best, idx)], prediction, (nodes, evaluated)



def profile(a, beta=1/3, k=128):
    """Illustration only. Euler--Maclaurin on the two Hurwitz tails."""
    def tail(y):
        return (-y**(beta+1)/(beta+1) + y**beta/2 - beta*y**(beta-1)/12
                + beta*(beta-1)*(beta-2)*y**(beta-3)/720)

    return fsum([*((j+a)**beta-j**beta for j in range(k)), tail(k+a), -tail(k)])


def figure():
    """Emit the two paths plus their approximate highest points."""
    for color, f in [("teal", lambda a: (1-a)*a**(1/3)), ("navy", profile)]:
        points = [(a, f(a)) for a in [i**3/100**3 for i in range(101)]]
        print(r"\draw[" + color + r",line width=1.5pt] plot coordinates {")
        for j in range(0, len(points), 4):
            print(" ".join(f"({x:.6f},{y:.6f})" for x, y in points[j:j+4]))
        print("};")
        lo, hi = 0.0, 1.0
        for _ in range(60):
            x, y = (2*lo+hi)/3, (lo+2*hi)/3
            if f(x) <= f(y):
                lo = x
            else:
                hi = y
        a = (hi+lo)/2
        print(r"\fill[" + color + f"] ({a:.6f},{f(a):.6f}) circle (2.7pt);")


def top(rows, q, best, metric):
    """All windows within discrepancy one, in decreasing score order."""
    cutoff = best[metric][0]-q
    return sorted((-pair[metric], l, m) for l, m, pair in rows if pair[metric] >= cutoff)


def checks(large):
    small = 0
    matches = [0, 0]
    for n in range(1, 57):
        for d in range(3, 7):
            for cap in sorted({max(1, n//2), n, n+3}):
                full, boxes = [], []
                q, exact, prediction = scan(n, d, cap, full)
                require(certify(n, d, cap, boxes)[:3] == (q, exact, prediction),
                        ("box vs full scan", n, d, cap))
                small += 1
                for i in range(2):
                    require(top(full, q, exact, i) == top(boxes, q, exact, i),
                            ('near maxima', n, d, cap, i))
                    matches[i] += int(exact[i] == prediction[i])
    print("full scans", small, "agreement with eventual models", *matches)
    require(all(0 < t < small for t in matches), ("coverage", matches))
    for a in (0, 0.05, 0.25, 0.5, 1):
        require(abs(profile(a, k=64)-profile(a, k=128)) < 1e-10, ("profile", a))
    cases = [(20, 3), (1945, 3), (2000, 3), (1225, 4), (1000, 5), (1000, 6)]
    if large:
        cases += [(9334, 3)]
    for n, d in cases:
        boxes = []
        q, best, pred, stats = certify(n, d, n, boxes)
        print("N", n, "d", d, "denominator", q, "boxes", stats[0],
              "nonempty centers", stats[1])
        for i, label in enumerate(("star", "arc")):
            near = top(boxes, q, best, i)
            gap = near[1][0]-near[0][0] if len(near) > 1 else ">1 unit"
            print(label, best[i], "model", pred[i], "within 1", len(near),
                  "gap numerator", gap)
        if (n, d) in ((1945, 3), (9334, 3), (1225, 4)):
            require(best == pred, ("expected match", n, d))
        if (n, d) == (20, 3):
            require(best[1] == (2496, [(4, 18)]), ("small example", best))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true", help="also test N=9334")
    parser.add_argument("--figure", action="store_true", help="only emit the TikZ paths")
    args = parser.parse_args()
    figure() if args.figure else checks(args.large)
