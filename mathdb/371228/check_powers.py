"""Powers.pdf. Exact longest missing run for integer d >= 3.

Python 3.10+, standard library. All search decisions use integers.
Only the displayed probability calculations use floating point numbers.
"""
from argparse import ArgumentParser
from math import sqrt, prod
from collections import Counter


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def first(lo, hi, test):
    """First true on [lo, hi] for a monotone predicate. Return hi+1 if none."""
    end = hi+1
    while lo < end:
        k = (lo+end)//2
        if test(k):
            end = k
        else:
            lo = k+1
    return lo


def level(n, d, m, s):
    """First admissible integer above the real minimum, including equality."""
    r = d-1
    w = (n*r*m)**r*m//d**d
    a = first(0, n*m, lambda k: k**r > w)-1
    return -a+((1-s+a) % 2)


def bands(n, d, m, s):
    """Return the first three bands, each a tuple of full lattice strings."""
    den = n**(d-1)
    h0 = level(n, d, m, s)

    def h(k):
        return k**d-m*k*den
    q = first(0, n-1, lambda k: h(k+1) >= h(k))
    low = h(q)

    def step(c):
        if c*den < low:
            return None
        i = first(0, q, lambda k: h(k) <= c*den)
        j = first(q, n, lambda k: h(k) > c*den)-1
        return i, j

    def pieces(c):
        big = step(c)
        if big is None:
            return ()
        small = step(c-1)
        if small is None:
            return (big,)
        a, b = big
        i, j = small
        return tuple((l, r) for l, r in [(a, i-1), (j+1, b)] if l <= r)
    return tuple(pieces(h0+2*t) for t in range(3))


def certified(n, d, s):
    """Return (answer or None, bound for omitted runs).

    None directs the caller to the linear fallback.
    """
    if d < 3 or n <= 0 or s not in (0, 1):
        raise ValueError((n, d, s))
    if n < 5*d*(d-1):
        return None, n
    den = n**(d-1)

    def c(k):
        return (k**d+den-1)//den
    best, bound = 0, 2*d
    for m in range(2, d+1, 2):
        b0, b1, b2 = bands(n, d, m, s)
        for a, b in b0+b1:
            if a == b == n and m == d:
                continue
            if a == 0 or b == n:
                return None, n
            left, right = c(a-1), c(b+1)
            if left % 2 != s or right % 2 != s:
                return None, n
            best = max(best, (right-left)//2-1)
        k2 = max((b-a+1 for a, b in b2), default=0)
        bound = max(bound, (k2+1)*(m//2)+d)
    return (best if best >= bound else None), bound


def direct(n, d):
    den = n**(d-1)
    return [(k**d+den-1)//den for k in range(n+1)]


def longest(c, s):
    n = len(c)-1
    occupied = set(c)
    cur = best = 0
    for y in range(2-s, n+1, 2):
        cur = 0 if y in occupied else cur+1
        best = max(cur, best)
    return best


def solve(n, d, s):
    fast, _ = certified(n, d, s)
    return fast if fast is not None else longest(direct(n, d), s)


def linear_bands(c, d, m, s):
    start = level(len(c)-1, d, m, s)
    result = [[], [], []]
    for k, ck in enumerate(c):
        h = ck-m*k-start
        if h not in (0, 2, 4):
            continue
        r = result[h//2]
        if r and r[-1][1] == k-1:
            r[-1] = (r[-1][0], k)
        else:
            r.append((k, k))
    return tuple(map(tuple, result))


def endpoint(n, d, s):
    """Exact length contributed by the selected terminal band for even d."""
    den = n**(d-1)

    def cutoff(y):
        return first(0, n, lambda t: (n-t)**d+(d*t-n-y)*den > 0)-1
    j = cutoff(1)
    z = (1-s-n) % 2
    k = j if z else cutoff(2)-j
    return d//2*(k+1)-2


def grid_example(n, d, m, s):
    """Is h-1 above the real minimum but below the lattice minimum?"""
    h = level(n, d, m, s)
    r = d-1
    den = n**r
    numerator = (n*r*m)**r*m
    above = h >= 1 or (1-h)**r*d**d <= numerator
    below = min(k**d-m*k*den for k in range(n+1)) > (h-1)*den
    require(above and below, ('lattice', n, d))
    b = bands(n, d, m, s)[0]
    require(len(b) == 1, ('joined band', n, d))
    a, z = b[0]
    return h, a, z, z-a+1


def verify(full=False):
    results = Counter()
    for d in range(3, 15):
        for n in [*range(1, 601 if full else 301), 1001, 2001, 10001, 30011]:
            c = direct(n, d)
            for s in (0, 1):
                v = longest(c, s)
                fast, bound = certified(n, d, s)
                if fast is None:
                    require(solve(n, d, s) == v, ('fallback', n, d, s))
                    results['fallback'] += 1
                else:
                    require(fast == v and fast >= bound, ('certified', n, d, s))
                    results['certified'] += 1
                for m in range(2, d+1, 2):
                    bs = bands(n, d, m, s)
                    require(bs == linear_bands(c, d, m, s), ('bands', n, d, m, s))
                    results['band triples'] += 1
                if d % 2 == 0 and n >= 10001:
                    e = endpoint(n, d, s)
                    a, b = bands(n, d, d, s)[(n+s) % 2][0]
                    require(c[a-1] % 2 == c[b+1] % 2 == s and
                            (c[b+1]-c[a-1])//2-1 == e <= v, ('terminal', n, d, s))
                    results['terminal'] += 1
    print('direct comparison', dict(results))
    for case, length in [((79, 3, 2, 0), 12), ((4588, 5, 4, 1), 47)]:
        data = grid_example(*case)
        print('joined', case, '(h, first, last, size)', data)
        require(data[-1] == length, case)
    c = direct(10001, 3)
    a = Counter(c[1:])
    vals = [a[j] for j in range(2, 10002, 2)]
    counts = vals.count(0), sum(max(0, v-1) for v in vals)
    require(counts == (1960, 1719) and (longest(c, 0), a[2]-1) == (108, 119), counts)
    print('d=3 n=10001 even zeros, surplus, longest, first request:',
          *counts, longest(c, 0), a[2]-1)
    for d in (3, 4, 5, 6, 10, 25, 80):
        for s in (0, 1):
            n = 10**36+1
            best, bound = certified(n, d, s)
            require(best is not None and best >= bound, (n, d, s))
            print('10^36+1', d, s, best, bound)


def distribution(y):
    if y <= 0:
        return 0.
    j = (max(0, 1-y*y)/(2*y))**2
    return (max(0, min(1, y*y/4)-max(0, j-1))+max(0, 1-j))/2


def scale(m, d):
    return sqrt(m*(m/d)**(1/(d-1))/(2*(d-1)))


def interior(y, d):
    return prod(distribution(y/scale(m, d)) for m in range(2, d, 2))


def probabilities():
    for d in (4, 6, 8, 10):
        rho = 4/d-(d-2)/(3*d*(d-1))
        for z in (0, 1):
            j = scale(d, d)*(1 if z else sqrt(2)-1)
            a = interior(j, d)
            print('d=%d z=%d C=%.10f mass=%.10f at threshold=%.10f' %
                  (d, z, j, a, a*(rho if z else rho**2/2)))


def plot():
    """TikZ coordinates for the two CDFs on the cover."""
    jump = scale(4, 4)*(sqrt(2)-1)
    for d, color, start in [(3, 'navy', 0.), (4, 'teal', jump)]:
        knots = {start, 1.32, *(i/200 for i in range(265) if i/200 >= start)}
        x = scale(2, d)
        knots.update(t*x for t in (1/sqrt(6), sqrt(2)-1, 1, 2) if t*x >= start)
        print(r'\draw['+color+r',line width=1.4pt] plot coordinates {')
        for y in sorted(knots):
            print('(%.8f,%.8f)' % (y, interior(y, d)))
        print('};')
    print(r'\draw[teal,line width=1.4pt] (0,0)--(%.8f,0);' % jump)
    print(r'\draw[teal,densely dashed] (%.8f,0)--(%.8f,%.8f);' %
          (jump, jump, interior(jump, 4)))
    print(r'\fill[teal] (%.8f,%.8f) circle (2.3pt);' % (jump, interior(jump, 4)))


if __name__ == '__main__':
    ap = ArgumentParser()
    ap.add_argument('--full', action='store_true')
    ap.add_argument('--solve', nargs=3, type=int, metavar=('N', 'D', 'S'))
    ap.add_argument('--plot', action='store_true')
    args = ap.parse_args()
    if args.plot:
        plot()
    elif args.solve:
        print(solve(*args.solve))
    else:
        verify(args.full)
        probabilities()
