"""Exact checks of the Krawtchouk rank and the binary density certificate."""
from collections import Counter
from fractions import Fraction
from math import comb


def require(ok, *detail):
    if not ok:
        raise ArithmeticError(detail)


def val(n):
    if n == 0:
        raise ZeroDivisionError
    return (n & -n).bit_length()-1


def borrow(n, r):
    return r.bit_count()+(n-r).bit_count()-n.bit_count()


def family(n, limit=None):
    if n < 40:
        return None
    a = val(n)
    if a > 4 or (a == 4 and n % 64 != 48):
        return None
    b = val(n-2) if a == 1 else 0
    if b > 4:
        return None
    if limit is None:
        # At r>=41 the common lower threshold for failure exceeds r/2.
        limit = min(n, max(40, 2*n.bit_length()))
    for r in range(1 if a == 0 else 4, limit+1):
        ell = r.bit_length()-1
        if a == 0:
            bound = r-1
        elif a == 1:
            bound = min(r-1, r-2*ell+b-2)
        else:
            bound = min(r-1-(a == 4)+2*(r % 2), r-ell+a-2+r % 2)
        if borrow(n, r) > bound:
            return None
    return a, b


def row(n, i):
    # Exact first-order differential recurrence of the generating polynomial.
    p = [1, n-2*i]
    for j in range(1, n):
        x = (n-2*i)*p[-1]-(n-j+1)*p[-2]
        require(x % (j+1) == 0)
        p.append(x//(j+1))
    return p


def census(limit):
    classes = Counter()
    for n in range(1, limit+1):
        kind = family(n)
        expected = (n+1)**2 - (0 if n % 2 else n-(n % 4 == 2))
        bins = [comb(n, r) for r in range(n+1)]
        require(all(val(x) == borrow(n, r) for r, x in enumerate(bins)))
        if n >= 40:
            require(kind == family(n, n))
        zeros = 0
        for i in range(n+1):
            p = row(n, i)
            for j, x in enumerate(p):
                zeros += not x
                if n <= 30:
                    direct = sum((-1)**k*comb(i, k)*comb(n-i, j-k) for k in range(j+1))
                    require(x == direct, n, i, j)
                if kind is None:
                    continue
                center = (2*i == n and j % 2 == 1) or (2*j == n and i % 2 == 1)
                require((x == 0) == center, n, i, j, x)
                if center:
                    continue
                v = val(x)-borrow(n, j)
                a, b = kind
                if a == 0:
                    want = 0
                elif a == 1:
                    want = val(i-n//2)+val(j-n//2)+1-b if i*j % 2 else 0
                elif i*j % 2:
                    want = 1-a
                elif (i+j) % 2:
                    even = i if i % 2 == 0 else j
                    want = val(even-n//2)+1-a
                else:
                    want = int(a == 4 and i % 4 == j % 4 == 2)
                require(v == want, n, i, j, v, want)
        if kind is not None:
            classes[kind] += 1
            require((n+1)**2-zeros == expected, n, zeros)
        if n in (9, 16, 17, 25, 49, 62, 67, 127):
            print('M', n, 'zeros', zeros, 'rank', (n+1)**2-zeros)
    print('All grids through', limit, 'checked. Certified sizes by class:', sorted(classes.items()))


def density():
    counts = Counter(family(m, 40) for m in range(40, 65536))
    del counts[None]
    require(counts == {(0, 0): 22992, (1, 2): 4031, (1, 3): 3583, (1, 4): 2044,
                       (2, 0): 6126, (3, 0): 3967, (4, 0): 1024})
    require(sum(counts.values()) == 43767)
    print('Residue classes at 16 bits:', sorted(counts.items()))
    tail = Fraction(40**3+6*40**2+18*40+26, 2**41)
    low = Fraction(sum(counts.values()), 65536)-tail
    require(low > Fraction(2, 3) and low > Fraction(667831, 1000000))
    print('Lower bound on natural density:', low, '> 0.667831 > 2/3')


if __name__ == '__main__':
    density()
    census(300)
