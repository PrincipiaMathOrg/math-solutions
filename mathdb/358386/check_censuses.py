"""Compare independent finite censuses in MathDB 358386.

The default command compares the two unimodal searches and checks
the first four fixed-linear sections twice. For all seven sections use
python check_censuses.py --full --jobs 4
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor

import cyclotomic_census
import prefix_census
import fixed_linear
import linear_independent
from check_growth import require

EXPECTED = [
    (0,0,0,0,0),
    (6,74,0,0,0),
    (238,336,0,0,0),
    (2547,1052,1021,672,680),
    (18848,2950,12939,10379,1994),
    (105998,7090,86001,74022,4948),
    (470289,15092,408536,366336,10736),
]


def unimodal():
    u, atoms = cyclotomic_census.census(66)
    v = prefix_census.census(66)
    require(u == sorted(v) == atoms and len(u) == 24, "unimodal censuses")
    require(Counter(n for n,_ in u) == {60:3,62:1,64:8,66:12}, "counts")
    fam = [p for n,p in u if set(p) <= {4,9,25,30}]
    require(fam == [(4,)*7+(9,)*4+(25,30)], "four-index example")
    print("Identical: all 24 products and their factorizations.", flush=True)


def compare(d, jobs):
    counts, hits = fixed_linear.section(d, jobs, check=d <= 4)
    require(counts == EXPECTED[d-1], "fixed section", d)
    tasks = linear_independent.start(d)
    if jobs == 1:
        rows = list(map(linear_independent.col, tasks))
    else:
        with ProcessPoolExecutor(max_workers=jobs) as pool:
            rows = list(pool.map(linear_independent.col, tasks))
    agree = (sum(n for n,_,_ in rows),max((m for _,m,_ in rows),default=0))
    require(agree == counts[:2], "independent candidate counts", d)
    direct = sorted(t for _,_,group in rows for t in group)
    require(direct == hits, "independent full lists", d)
    print("Identical ordered lists, d =", d, "size", len(hits), flush=True)


if __name__ == "__main__":
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--full", action="store_true")
    arg.add_argument("--jobs", type=int, default=1)
    opts = arg.parse_args()
    if opts.jobs <= 0:
        arg.error("choose a positive job count")
    unimodal()
    for d in range(1, 8 if opts.full else 5):
        compare(d, opts.jobs)
    if opts.full:
        weak = sum(c[2] for c in EXPECTED)
        strict = sum(c[3] for c in EXPECTED)
        require(weak == 508497 and strict == 451409, "totals")
        print("All sections: 508497 log-concave, 451409 strict.")
