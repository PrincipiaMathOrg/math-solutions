"""Small exact checks for the maximal variation note, standard library only."""
from fractions import Fraction as Q
from itertools import product


def average(f, x, r):
    return Q(sum(f.get(i, 0) for i in range(x - r, x + r + 1)), 2 * r + 1)


def full(f, x):
    limit = max(abs(x - i) for i in f)
    return max((average(f, x, r), r) for r in range(limit + 1))


def block_tests():
    count = 0
    for length in range(1, 21):
        f = dict.fromkeys(range(length), 1)
        for d in range(1, 26):
            x = -d
            assert full(f, x)[0] == Q(length, 2*d + 2*length - 1)
            best = Q(0)
            for cap in range(21):
                best = max(best, average(f, x, cap))
                m = max(0, min(length, cap - d + 1))
                assert best == Q(m, 2*d + 2*m - 1)
                count += 1
    print("Exact block profile checks:", count)


def atoms(f):
    """Nonnegative input on sites 0..6. The minimum on [0,8) is zero."""
    out = []
    for length in (1, 2, 4):
        for a in range(0, 8, length):
            parent = a - a % (2*length)
            m = min(f.get(i, 0) for i in range(a, a+length))
            c = min(f.get(i, 0) for i in range(parent, parent+2*length))
            if m > c:
                out.append((a, a+length-1, m-c))
    return out


def count_sites(a, b, x, r):
    return max(0, min(b, x+r) - max(a, x-r) + 1)


def atom_tests():
    edges = profiles = 0
    for values in product(range(3), repeat=7):
        f = dict(enumerate(values))
        pieces = atoms(f)
        assert all(sum(v for a, b, v in pieces if a <= i <= b) == f.get(i, 0)
                   for i in range(-1, 9))
        maxima = {i: full(f, i) for i in range(-4, 11)}
        for n in range(-4, 10):
            x, y = (n, n+1) if maxima[n][0] >= maxima[n+1][0] else (n+1, n)
            big, r = maxima[x]
            change = big - maxima[y][0]
            upper = big - average(f, y, r+1)
            assert 0 <= change <= upper
            expansion = Q(0)
            for a, b, v in pieces:
                diff = (Q(count_sites(a, b, x, r), 2*r+1)
                        - Q(count_sites(a, b, y, r+1), 2*r+3))
                if diff > 0:
                    d = min(abs(n-a+1), abs(n-b))
                    length = b-a+1
                    assert d+1 <= 2*r+3
                    assert diff <= Q(2*min(length, 2*r+1), (2*r+1)*(2*r+3))
                    assert diff <= 18*min(Q(1, d+1), Q(length, (d+1)**2))
                expansion += v*diff
            assert expansion == upper
            edges += 1
        profiles += 1
    print("Dyadic decompositions:", profiles, "adjacent-window tests:", edges)


def positive(x):
    return max(x, 0)


def local_potential(slopes, radius):
    v = [0]
    for s in slopes:
        v.append(v[-1]+s)
    def peak(x):
        return max(Q(sum(v[x-r:x+r+1]), 2*r+1) for r in range(radius+1))
    return peak(radius+1) - peak(radius)


def slope_tests():
    count = 0
    for l, m, r in product(range(-7, 8), repeat=3):
        result = local_potential([l, m, r], 1)
        assert result == m+Q(positive(r-m)-positive(m-l), 3)
        for i in range(3):
            v = [l, m, r]
            v[i] += 1
            assert local_potential(v, 1) >= result
        count += 1
    print("Signed slope formula and monotonicity checks at R=1:", count)
    # A direct extension of coordinate monotonicity already fails at R=2.
    for v in product(range(-2, 3), repeat=5):
        before = local_potential(v, 2)
        for i in range(5):
            new = list(v)
            new[i] += 1
            after = local_potential(new, 2)
            if after < before:
                print("R=2 monotonicity obstruction:", v, "->", tuple(new), before, "->", after)
                return
    raise AssertionError("Missing monotonicity witness")


if __name__ == "__main__":
    block_tests()
    atom_tests()
    slope_tests()
