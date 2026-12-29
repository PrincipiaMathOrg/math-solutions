"""Enumerate basic cyclotomic generators by a ranked binomial transform.

python ranked_atoms.py 18 --check
python ranked_atoms.py 22 --class unimodal --list

The full transform retains the whole lower set of exponent vectors. Memory
requirements grow rapidly. For the restricted minimum use cyclotomic_census.py.
The only local import is check_growth.py. No third-party packages are needed.
"""
import argparse
from collections import Counter, defaultdict
from itertools import product as cartesian
from math import comb, prod
from check_growth import phi, multiply, prime, require


def index_rows(D, no_prime):
    tot = list(range(2*D*D+1))
    for n in range(2, len(tot)):
        if tot[n] == n:
            for j in range(n, len(tot), n):
                tot[j] -= tot[j]//n
    for n in range(2, len(tot)):
        if tot[n] <= D and (not no_prime or not prime(n)):
            q = phi(n)
            require(len(q) == tot[n]+1, "totient", n)
            yield n, q


def catalog(D, no_prime):
    # Sorted tuples encode multiplicities, one entry per copy.
    polys = {(): (1,)}
    for n, q in index_rows(D, no_prime):
        for e in list(polys):
            a = polys[e]
            while len(a)+len(q)-2 <= D:
                e += (n,)
                a = multiply(a, q)
                polys[e] = a
    return polys


def member(a, kind):
    if len(a) == 1:
        return False
    if kind == "positive":
        return min(a) >= 0
    if kind == "unimodal":
        return all(a[j] >= a[j-1] for j in range(1, (len(a)+1)//2))
    if kind == "logconcave":
        return (min(a) > 0 and
                all(a[j]**2 >= a[j-1]*a[j+1] for j in range(1, len(a)-1)))
    raise ValueError(kind)


def fibers(polys):
    # Descending rank allows an in-place binomial transform, since all
    # smaller coordinates in this fiber are still unmodified.
    out = defaultdict(list)
    for e in sorted(polys, key=len, reverse=True):
        for n in set(e):
            out[n].append(e)
    return out


def transform(data, groups, sign):
    for n, vectors in groups.items():
        for e in vectors:
            j, m = e.index(n), e.count(n)
            s = data[e]
            for r in range(1, m+1):
                s += sign**r * comb(m, r) * data[e[:j]+e[j+r:]]
            data[e] = s


def split_counts(D, polys, groups, kind):
    # Use base B=2^(2D+1). In the final polynomial each coefficient
    # counts pairs of subsets of at most D labeled copies, hence < B.
    # Intermediate evaluations are exact signed integers.
    bits = 2*D+1
    good = {e for e, a in polys.items() if member(a, kind)}
    work = {e: (1 << (bits*len(e))) if e in good else 0 for e in polys}
    transform(work, groups, 1)
    for e in work:
        work[e] *= work[e]
    transform(work, groups, -1)
    mask = (1 << bits)-1
    return good, {e: (work[e] >> (bits*len(e))) & mask for e in polys}


def reference(e, good):
    # Independent direct count of all proper splits, with labeled copies.
    blocks = sorted(Counter(e).items())
    result = 0
    for choices in cartesian(*(range(c+1) for _, c in blocks)):
        a = tuple(n for (n, c), j in zip(blocks, choices) for _ in range(j))
        if a not in good:
            continue
        b = tuple(n for (n, c), j in zip(blocks, choices) for _ in range(c-j))
        if b in good:
            result += prod(comb(c, j) for (_, c), j in zip(blocks, choices))
    return result


def run(D, kinds, no_prime, cross, listing):
    polys = catalog(D, no_prime)
    print("Multisets including the empty one:", len(polys))
    groups = fibers(polys)
    for kind in kinds:
        good, counts = split_counts(D, polys, groups, kind)
        if cross:
            for e, value in counts.items():
                require(value == reference(e, good), "ranked split", kind, e)
            print("Direct split counts match:", kind, len(counts))
        require(all(e in good for e, value in counts.items() if value),
                "monoid closure", kind)
        atoms = sorted((len(polys[e])-1, e) for e in good if not counts[e])
        am = Counter(d for d, e in atoms)
        el = Counter(len(polys[e])-1 for e in good)
        print(kind, "degree elements atoms")
        for d in range(1, D+1):
            print(d, el[d], am[d])
        if listing:
            for d, e in atoms:
                print("ATOM", kind, d, *e)


if __name__ == "__main__":
    possibilities = ("positive", "unimodal", "logconcave")
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("D", type=int)
    arg.add_argument("--class", dest="kind", choices=possibilities)
    arg.add_argument("--no-prime", action="store_true", help="exclude prime indices")
    arg.add_argument("--check", action="store_true", help="cross-check every split count directly")
    arg.add_argument("--list", action="store_true", help="write the atom index multisets")
    args = arg.parse_args()
    if args.D < 0:
        arg.error("D must be nonnegative")
    run(args.D, (args.kind,) if args.kind else possibilities,
        args.no_prime, args.check, args.list)
