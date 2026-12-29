"""Second exhaustive proof of the degree-60 minimum, using list coefficients.

No dependency outside the Python standard library and check_growth.py.
Run python prefix_census.py (bound 60) or python prefix_census.py 66.
"""
from collections import Counter
from sys import argv
from check_growth import multiply, phi, require


def factor_rows(D):
    # The totient sieve is independent of the polynomial construction.
    t = list(range(2*D*D+1))
    for p in range(2, len(t)):
        if t[p] == p:
            for i in range(p, len(t), p):
                t[i] -= t[i]//p
    for n in range(4, len(t)):
        if t[n] >= n-1 or t[n] > D:
            continue
        f = phi(n)
        require(len(f) == t[n]+1 and f == f[::-1] and f[0] == 1, "row", n)
        w = next(i for i in range(1, len(f)) if f[i])
        require(abs(f[w]) == 1, "first coefficient", n)
        yield w, t[n], n, f


def census(D):
    # Order by the first degree w at which a factor can change a product.
    rows = sorted(factor_rows(D))
    stack = [(0, (), (1,))]
    hits = set()
    checked = 0
    while stack:
        first, orders, a = stack.pop()
        d = len(a)-1
        # If the first descent occurs in the first half, some later
        # factor must change a coefficient at or before that descent.
        bad = next((j for j in range(1, d//2+1) if a[j] < a[j-1]), None)
        if not bad and d:
            key = (d, tuple(sorted(orders)))
            require(key not in hits, "duplicate", key)
            hits.add(key)
        checked += 1
        for i in range(first, len(rows)):
            w, cost, n, f = rows[i]
            if bad and w > bad:
                break
            if d+cost > D:
                continue
            # In the current w block, factors of cost >= cost
            # can repair a deficit at w by at most one per copy.
            # Higher blocks contribute zero at w.
            left = a[w-1] if w <= d+1 else 0
            val = a[w] if w <= d else 0
            if 2*w <= d+cost and val + (D-d)//cost < left:
                continue
            stack.append((i, orders+(n,), multiply(a, f)))
    print("Factor rows", len(rows), "visited (including unit)", checked)
    print("Unimodal by degree", sorted(Counter(d for d, _ in hits).items()))
    for d, ids in sorted(hits):
        print("HIT", d, *ids)
    return hits


if __name__ == "__main__":
    limit = int(argv[1]) if len(argv) > 1 else 60
    if limit < 0:
        raise SystemExit("Nonnegative degree bound required")
    census(limit)
