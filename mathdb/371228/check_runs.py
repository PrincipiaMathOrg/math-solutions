"""Finite checks for Runs.pdf. Python 3.10+, standard library, integer arithmetic."""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import gcd, isqrt
from argparse import ArgumentParser


def check(ok, data):
    if not ok:
        raise ArithmeticError(data)


def cut(n, h):
    return (n+h*h)**2 // (4*n*h*h) if h*h <= n else 0


def closed(n, h):
    if n < h**4:
        raise ValueError((n, h))
    return n//(4*h) - int(n % (4*h) == 0 and n % (4*h*h) != 0)


def ceiling(k, n):
    return (k*k+n-1)//n


def squarepart(n):
    """Largest positive t with t^2 dividing n."""
    return max(t for t in range(1, isqrt(n)+1) if n % (t*t) == 0)


@cache
def forms(c):
    """Twice the proper class number divided by the unit count for -c."""
    check(c % 4 in (0, 3), ('discriminant', c))
    count = 0
    for a in range(1, isqrt(c//3)+1):
        for b in range(c % 2, a+1, 2):
            z, rem = divmod(b*b+c, 4*a)
            if not rem and a <= z and gcd(a, b, z) == 1:
                count += 1 if b == 0 or b == a or a == z else 2
    return Fraction(count, {3: 3, 4: 2}.get(c, 1))


def class_difference(n):
    power = n & -n
    odd = n//power
    top = sum(forms(2*power*e) for e in range(1, odd+1, 2) if odd % e == 0)
    return top-Fraction(squarepart(2*n)-squarepart(n), 2)


def direct(d, s):
    """Read only the prescribed parity, including the last level."""
    ans, current = [], []
    for y in range(2-s, len(d), 2):
        if d[y] == 0:
            current.append(y)
        elif current:
            ans.append(tuple(current))
            current = []
    if current:
        ans.append(tuple(current))
    return ans


TIES = {n: (4,) for n in (21, 25, 26, 31, 36, 37, 64, 65, 81, 82, 83, 84, 144)}
TIES.update({24: (6,), 38: (4, 6), 39: (4, 6), 49: (4, 6), 40: (4, 10)})


def verify(n):
    r = [isqrt(n*j) for j in range(n+1)]
    d = [0]+[r[j]-r[j-1] for j in range(1, n+1)]
    limit = isqrt(n)+2
    zero = []
    total_runs = 0
    for s in (0, 1):
        p = (s+n+1) % 2
        js = range(2-p, n+1, 2)
        runs = direct(d, s)
        total_runs += len(runs)
        reflected = []
        for j in js:
            if d[j] >= 2:
                start, end = n+j+1-2*r[j], n+j-3-2*r[j-1]
                u = tuple(range(start, end+1, 2))
                check(len(u) == d[j]-1 and 1 <= start <= end <= n, ('bounds', n, j))
                for y in u:
                    check(ceiling(n-r[y], n) == j, ('inverse', n, y))
                reflected.append(u)
        check(runs == sorted(reflected), ('maximal runs', n, s))
        count = Counter(map(len, runs))
        long = max(count, default=0)
        which = tuple(j for j in js if d[j] == long+1 and long)
        if p == 1:
            expected, sources = isqrt(n)-1, (1,)
        elif n == 16:
            expected, sources = 1, (4,)
        else:
            expected = max(0, isqrt(2*n)-isqrt(n)-1)
            sources = (2,)+TIES.get(n, ())
        if not expected:
            sources = ()
        check((long, which) == (expected, sources), ('maximum', n, s, which))
        e = [0]+[sum(d[j]-h for j in range(2-p, cut(n, h)+1, 2))
                 for h in range(1, limit+1)]
        z = sum(map(len, runs))
        zero.append(z)
        check((z, len(runs)) == (e[1], e[1]-e[2]), ('counts', n, s))
        for h in range(1, limit-1):
            check(count[h] == e[h]-2*e[h+1]+e[h+2], ('length', n, s, h))
        if s == 0:
            combined = e
        else:
            combined = [a+b for a, b in zip(combined, e)]
    check(sum(zero) == n//4, ('total', n))
    for h in range(1, limit+1):
        j = cut(n, h)
        check(combined[h] == r[j]-h*j, ('cut', n, h))
        if n >= h**4:
            check(combined[h] == closed(n, h), ('periodic', n, h))
    if n % 2:
        mid = n//2
        signed = sum((-1)**ceiling(k, n) for k in range(1, mid+1))
        check(2*zero[0] == n//4+signed+ceiling(mid, n) % 2, ('odd', n))
    else:
        g = zero[0]-zero[1]
        check(g == class_difference(n), ('forms', n, g))
        check(g >= 0 and ((g == 0) == (n == 2*isqrt(n//2)**2 and n & (n-1) == 0)),
              ('equality', n, g))
    return total_runs


def large():
    checks = 0
    for h in list(range(1, 201))+[10**12+1, 2**127, 10**90+7]:
        for anchor in (h**4, 4*h*h*(h**3+1), 4*h*(h**4+1)):
            for delta in (-1, 0, 1, h, 2*h, 4*h-1):
                n = anchor+delta
                if n < h**4:
                    continue
                j = cut(n, h)
                check(isqrt(n*j)-h*j == closed(n, h), ('large', n, h))
                checks += 1
    return checks


def lipschitz(m):
    n = 8*m+1
    c = [2*k if 8*k <= n else (n+3)//4 if 4*k <= n else
         (8*k-n+3)//4 if 8*k <= 5*n else n for k in range(n+1)]
    check(c[0] == 0 and c[-1] == n, ('endpoints', n))
    check(all(b > a or (a == b and a % 2) for a, b in zip(c, c[1:])), ('no even flat', n))
    check(set(range(2, n, 2)) <= set(c), ('no even skip', n))


def main():
    parser = ArgumentParser()
    parser.add_argument('--limit', type=int, default=3000)
    n = parser.parse_args().limit
    if n < 186:
        parser.error('use --limit 186 or higher to include every finite tie test')
    runs = sum(verify(i) for i in range(1, n+1))
    for m in range(1, 501):
        lipschitz(m)
    print('n = 1..%d, %d maximal runs in both parities' % (n, runs))
    print(large(), 'large or boundary tests, 500 Lipschitz examples')


if __name__ == '__main__':
    main()
