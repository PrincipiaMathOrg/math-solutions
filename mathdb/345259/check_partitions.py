"""Independent checks for the staircase formulas and exceptional profiles."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import factorial

from verify_minima import check, profiles


def by_sizes(m, n, limit):
    """Multiply the factors 1 + t*(y*q^j + y^2*q^(2j) + ...).

    The result is indexed by (length, weight, number of distinct sizes).
    Keep the t polynomial as one integer in radix 2^(m+n). Each count is
    at most the total number binomial(m+n,m) of diagrams, below the radix.
    """
    bits = m+n
    mask = (1 << bits)-1
    table = {(0, 0): 1}
    for j in range(1, n+1):
        nxt = defaultdict(int, table)
        for (length, weight), polynomial in table.items():
            for k in range(1, min(m-length, (limit-weight)//j)+1):
                nxt[length+k, weight+k*j] += polynomial << bits
        table = nxt
    result = Counter()
    for (length, weight), value in table.items():
        i = 0
        while value:
            count = value & mask
            if count:
                result[length, weight, i] = count
            value >>= bits
            i += 1
        check(i <= min(m, n)+1)
    return result


def stairs(m):
    w = m*(m+1)//2
    table = by_sizes(m, m, w)
    f = [sum(table[k, w, j] for k in range(m+1)) for j in range(m+1)]
    check(f[m-2:] == [missing(m), 0, 1], m)
    return tuple(sum(f[r]*factorial(r)//factorial(r-j) for r in range(j, m+1))
                 for j in range(m+1))


def missing(m):
    h = m//2
    return (4*h**3 + (3 if m%2 else -3)*h*h-h)//3


def main():
    for m in range(1, 7):
        for n in range(1, 7):
            direct = Counter((m-row.count(0), sum(row), len(set(row)-{0}))
                             for row in combinations_with_replacement(range(n+1), m))
            check(by_sizes(m, n, m*n) == direct, m, n)
    print('Direct enumeration and the product agree on all 36 small boxes.')
    exceptional = profiles(max_side=25)
    for m in range(2, 26):
        g = stairs(m)
        if m >= 5:
            check(g == exceptional[m], m)
    print('All 21 exceptional profiles match the product over part sizes.')
    for m in range(2, 501):
        # Direct enumeration of the missing and added pairs, grouped by sum.
        pairs = Counter(a+b for a in range(1, m+1) for b in range(a+1, m+1))
        f = sum(count*(count-1+(v%2 == 0)+(v <= m)) for v, count in pairs.items())
        check(f == missing(m), m, f)
        H = F(1, 2) + F(f, m*(m-1))
        check(6*H > m, m)
        if m >= 15:
            j, k = (2, 2) if m <= 16 else (1, 4) if m <= 18 else (2, 3)
            check(j*k*H > m-j-k and m-1-j-k > (j+1)*(k+1), m)
        if m >= 25:
            check(6*H > m-3 and m-4 > 20, m)
    print('Missing-size counts and the claimed families passed through side 500.')


if __name__ == '__main__':
    main()
