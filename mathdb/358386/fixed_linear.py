"""Exhaust the log-concave four-index family at a fixed linear coefficient.

python fixed_linear.py 4 --check
python fixed_linear.py 7 --jobs 4

There is no degree cutoff. The first four inequalities supply finite
bounds. The larger sections require substantially more running time.
"""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from itertools import islice

from check_growth import require, multiply
from four_factors import FACTORS, degree, coefficients


def columns(d):
    # All candidates passing the increase tests through index 4 and the
    # curvature tests at 1,2,3,4. The c bound is precisely the last test.
    if d < 1:
        raise ValueError("positive d required")
    for a in range(d*(d+1)//2+1):
        for b in range((12*a*a-12*a*d+d*d*(d*d+11))//(12*d)+1):
            p = tuple(islice(coefficients((a,b,0,d)), 6))
            # Only (0,0,0,1) ends before position five in the half list.
            if len(p) < 6:
                p += (p[-2],)
            if min(p[i+1]-p[i] for i in range(4)) < 0:
                continue
            if min(p[j]**2-p[j-1]*p[j+1] for j in (1,2,3)) < 0:
                continue
            cmax = p[4]**2//p[3]-p[5]
            if cmax >= 0:
                yield a, b, d, cmax


def half_base(a, b, d):
    # Build Q1^a Q2^b Q4^d by ordinary convolution, independently of (1).
    p = (1,)
    for i, e in ((0,a), (1,b), (3,d)):
        for _ in range(e):
            p = multiply(p, FACTORS[i])
    require(p == p[::-1], "base reciprocity")
    return list(p[:len(p)//2+1])


def extend(p):
    # (1-z^5) * new = (1-z^25) * old. Store only the first half.
    m = len(p)-1
    out = [0]*(m+11)
    for j in range(m+1):
        out[j] = p[j]+(out[j-5] if j >= 5 else 0)-(p[j-25] if j >= 25 else 0)
    for j in range(m+1, m+11):
        u = p[2*m-j] if j <= 2*m else 0
        out[j] = u+(out[j-5] if j >= 5 else 0)-(p[j-25] if j >= 25 else 0)
    return out


def status(p):
    # -1 means failure, 0 weak only, 1 strict. The middle product uses
    # the preceding coefficient twice, by reciprocity.
    if p[-1] < p[-2] or p[-1] <= 0:
        return -1
    strict = p[-1] > p[-2]
    u, v = p[0], p[1]
    for i in range(2, len(p)):
        w = p[i]
        if v <= 0 or v < u:
            return -1
        t = v*v-u*w
        if t < 0:
            return -1
        if t == 0:
            strict = False
        u, v = v, w
    return int(strict)


def one_column(data):
    a, b, d, cmax, check = data
    p = half_base(a,b,d)
    hits = []
    for c in range(cmax+1):
        if c:
            p = extend(p)
        x = (a,b,c,d)
        require(2*(len(p)-1) == degree(x), "degree", x)
        st = status(p)
        if check:
            ref = list(coefficients(x))
            require(p == ref, "recurrence", x)
            f = ref + ref[-2::-1]
            low = min(f[j]**2-f[j-1]*f[j+1] for j in range(1,len(f)-1))
            value = -1 if min(f) <= 0 or low < 0 else int(low > 0)
            require(value == st, "curvature", x)
        if st >= 0:
            hits.append((c, st))
    return a,b,d,cmax,hits


def section(d, jobs=1, check=False, listing=False):
    entries = [row+(check,) for row in columns(d)]
    # Assign long columns first and restore deterministic order afterwards.
    entries.sort(key=lambda x: -x[3])
    if jobs == 1:
        rows = list(map(one_column, entries))
    else:
        with ProcessPoolExecutor(max_workers=jobs) as pool:
            rows = list(pool.map(one_column, entries))
    tested = sum(row[3]+1 for row in rows)
    maxdeg = max((degree((a,b,cap,d)) for a,b,d,cap,_ in rows), default=0)
    hits = [(a,b,c,d,degree((a,b,c,d)),st)
            for a,b,d,cap,found in sorted(rows) for c,st in found]
    answer = (tested,maxdeg,len(hits),sum(row[5] for row in hits),
              max((row[4] for row in hits),default=0))
    print("d tested max_candidate_degree weak strict max_degree", d, *answer, flush=True)
    print("SHA256 of the ordered tuple list:", sha256(repr(hits).encode()).hexdigest(), flush=True)
    if listing:
        for row in hits:
            print("HIT", *row)
    return answer, hits


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("d", type=int)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--check", action="store_true", help="check every coefficient using (1)")
    parser.add_argument("--list", action="store_true")
    args = parser.parse_args()
    if args.d < 1 or args.jobs < 1:
        parser.error("d and jobs must be positive")
    section(args.d, args.jobs, args.check, args.list)
