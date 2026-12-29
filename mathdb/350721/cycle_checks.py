"""Exact finite checks of the cycle splice, forest toggle, support and witnesses."""
from argparse import ArgumentParser
from collections import Counter
from itertools import permutations, product
from math import comb, factorial


def require(ok, *where):
    if not ok:
        raise ArithmeticError(where)


def cycles(p):
    seen = {0}
    out = []
    for v in range(1, len(p)):
        if v in seen:
            continue
        a = []
        while v not in seen:
            seen.add(v)
            a.append(v)
            v = p[v]
        out.append(tuple(a))
    return out


def rlm(p):
    m = len(p)
    r = []
    for j in reversed(p[1:]):
        if j < m:
            m = j
            r.append(j)
    return tuple(reversed(r))


def stats(p):
    return rlm(p), tuple(sorted(v for i, v in enumerate(p) if v > i))


def swap(p, i, j):
    w = list(p)
    w[i], w[j] = w[j], w[i]
    return tuple(w)


def code(p):
    a = list(p)
    f = [0]*len(p)
    for i in range(len(p)-1, 0, -1):
        f[i] = a.pop()
        if f[i] != i:
            a[a.index(i)] = f[i]
    return tuple(f)


def perm(f):
    p = [0]
    for i, t in enumerate(f[1:], 1):
        if i != t:
            p[p.index(t)] = i
        p.append(t)
    return tuple(p)


def journal(f):
    """The four cases in Alexandersson and Getachew Kebede, Sec. 3.1."""
    m = sorted(set(f[1:]))
    g = list(f)
    for i, h in enumerate(m[1:], 1):
        if f[h] == h:
            g[h] = m[i-1]
        elif f.count(1) >= 3:
            g[h] = h
        elif (h < m[-1] and f[2] == 1 and f.count(1) == 2 and
              f[h+1] == h and f.count(h) >= 2):
            j = m[i+1]
            g[j] = h if f[j] == j else j
        else:
            continue
        return tuple(g)
    return f


def toggle(f):
    m = sorted(set(f[1:]))
    for j, h in zip(m, m[1:]):
        if f[h] == h or f.count(j)-(f[j] == j) >= 2:
            require(f[h] in (j, h), "edge", f)
            g = list(f)
            g[h] = j if f[h] == h else h
            return tuple(g)
    return f


def pei_zeng(p):
    """Lift the smaller involution recursively through the reduction of Sec. 3.1."""
    if p[1] > 2 and p[2] == 1:
        small = (0, p[1]-1) + tuple(x-1 for x in p[3:])
        q = pei_zeng(small)
        return (0, q[1]+1, 1) + tuple(x+1 for x in q[2:])
    for i in range(1, len(p)-1):
        if p[i] != i+1:
            return swap(p, i, i+1)
    return p


def splice(p, a, b):
    m = min(b)
    if max(a) < m:
        i = m-1
    else:
        i = next(x for x in a if x < m < p[x])
    return swap(p, i, m)


def support(n):
    """Produce a single-cycle representative of each proposed support element."""
    for letters in product("RDE", repeat=n-2):
        r = (1,) + tuple(i for i, c in enumerate(letters, 2) if c == "R")
        e = tuple(i for i, c in enumerate(letters, 2) if c == "E") + (n,)
        h = next((i for i in range(n-1, 1, -1) if i not in r), None)
        if h is not None and h not in e:
            continue
        f = [0, 1, 1]
        for i in range(2, n):
            if h is None or i > h or letters[i-2] == "D":
                f.append(i)
            else:
                f.append(max(j for j in r if j < i))
        p = perm(f)
        require(stats(p) == (r, e) and len(cycles(p)) == 1, "support", p, r, e)
        yield r, e


def witnesses(a, b):
    n = a+b+2
    A, B = a+1, a+2
    U = tuple(range(2, a+1))
    V = tuple(range(a+3, n))
    key = ((1, A)+V, U+(B, n))
    choices = [p for mid in permutations((1, A, B, n)) for p in [(0,)+U+mid+V]
               if stats(p) == key and all(p[j] != j for j in range(1, n+1))]
    types = [tuple(map(len, cycles(p))) for p in choices]
    require(types == [(a, 2, b), (a, b+2), (a+2, b), (n,), (a+1, b+1), (n,)],
            "six rows", a, b, types)
    for i, j in [(0, 2), (1, 3), (4, 5)]:
        require(pei_zeng(choices[i]) == choices[j], "six-row toggle")
    return key


def unmatched(f, g, cs):
    """If attached, find the sizes cut in its own component, via ancestor chains."""
    if f == g:
        return 1, 1
    h = next(i for i in range(1, len(f)) if f[i] != g[i])
    if f[h] == h:
        return None
    def below(i):
        while i > h and f[i] != i:
            i = f[i]
        return i == h
    b = sum(below(i) for i in range(h, len(f)))
    t = next(len(c) for c in cs if h in c)
    require(t-b >= 2 and b >= 2, "proper split", f)
    return b, t-b


def exhaustive(n):
    cut = range(2, n+1)
    direct = {k: Counter() for k in cut}
    residue = {k: Counter() for k in cut}
    occupied, one, image = set(), set(), set()
    der = fixed = 0
    for word in permutations(range(1, n+1)):
        if any(i == x for i, x in enumerate(word, 1)):
            continue
        p = (0,)+word
        der += 1
        cs = cycles(p)
        t = min(map(len, cs))
        sg = (-1)**(n-1+sum(x > y for i, x in enumerate(word) for y in word[i+1:]))
        require(sg == (-1)**(len(cs)-1), "sign", p)
        key = stats(p)
        occupied.add(key)
        if len(cs) == 1:
            one.add(key)
        if len(cs) == 2 and t >= n//2:
            q = splice(p, *cs)
            require(q not in image and stats(q) == key and len(cycles(q)) == 1, "splice", p)
            image.add(q)
        f = code(p)
        require(perm(f) == p and (rlm(f), tuple(i for i in range(1, n+1) if i not in f)) == key,
                "code", p)
        g = toggle(f)
        require(g == journal(f) and toggle(g) == f and perm(g) == pei_zeng(p), "involutions", p)
        if f == g:
            fixed += 1
            require(len(cs) == 1, "fixed", f)
        else:
            q = perm(g)
            require(stats(q) == key and (len(cycles(q))-len(cs)) in [-1, 1], "partner", q)
        split = unmatched(f, g, cs)
        for k in range(2, t+1):
            direct[k][key] += sg
            if split and min(split) < k:
                residue[k][key] += sg
    require(fixed == n-1, "matchless", n)
    require(occupied == one == set(support(n)), "support", n)
    require(len(one) == (3**(n-2)+1)//2, "number of terms", n)
    require(der == sum((-1)**j * (factorial(n)//factorial(j)) for j in range(n+1)), "derangements")
    negative = []
    for k in cut:
        require(all(direct[k][q] == residue[k][q] for q in one), "residual sum", n, k)
        negative.append(sum(c < 0 for c in direct[k].values()))
        require(bool(negative[-1]) == (k >= 3 and n >= 2*k+2), "cutoff", n, k)
        if k >= 3:
            for a in range(k, n-k-1):
                require(direct[k][witnesses(a, n-a-2)] == -1, "family", n, k)
    print(n, "derangements", der, "one-cycle support", len(one),
          "balanced splices", len(image), "negative terms for k=2,...,n", negative, flush=True)


def balanced(n):
    """Test all two-cycle inputs at the boundary, without generating n! words."""
    from itertools import combinations
    k = n//2
    images = set()
    count = 0
    for s in sorted({k, n-k}):
        for right in combinations(range(2, n+1), s):
            left = tuple(i for i in range(2, n+1) if i not in right)
            for u in permutations(left):
                a = (1,)+u
                for v in permutations(right[1:]):
                    b = (right[0],)+v
                    w = [0]*(n+1)
                    for c in a, b:
                        for i, j in zip(c, c[1:]+c[:1]):
                            w[i] = j
                    p = tuple(w)
                    q = splice(p, a, b)
                    key = bytes(q)
                    require(key not in images and len(cycles(q)) == 1 and stats(p) == stats(q),
                            "boundary failure", p)
                    images.add(key)
                    count += 1
    want = sum(comb(n-1, s)*factorial(s-1)*factorial(n-s-1) for s in {k, n-k})
    require(len(images) == count == want, "boundary coverage")
    print(n, "balanced cycle splices", count, flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=9)
    parser.add_argument("--boundary", type=int, default=11)
    args = parser.parse_args()
    require(2 <= args.through <= args.boundary, "ranges")
    for n in range(2, args.through+1):
        exhaustive(n)
    for n in range(max(4, args.through+1), args.boundary+1):
        balanced(n)
    for a in range(3, 34):
        for b in range(3, 34):
            witnesses(a, b)
    print("Six-row family checked at 961 parameter pairs.")
