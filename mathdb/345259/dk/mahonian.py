"""Finite cross-checks for Mahonian.tex. Only the partition edge is used in a proof."""
from functools import lru_cache
from math import comb, factorial, prod


def edge():
    # Strict log-concavity of the ordinary partition numbers below 2600.
    p = [1] + [0]*2600
    for i in range(1, 2601):
        for j in range(i, 2601):
            p[j] += p[j-i]
    defect = [p[j]**2-p[j-1]*p[j+1] for j in range(1, 2600)]
    assert min(defect[25:]) == 3052
    assert defect[24] == -2936
    assert [i for i, v in enumerate(defect, 1) if v <= 0] == list(range(1, 26, 2))
    print('Partition edge: 2574 positive differences at 26..2599, failure at 25.')


def profiles(n, cap):
    if n == 0:
        yield ()
    else:
        for b in range(1, min(cap, n)+1):
            for tail in profiles(n-b, b):
                yield (b,) + tail


@lru_cache(maxsize=None)
def distribution(a):
    # Append the final letter. Each larger preceding letter adds one inversion.
    # Relabel types in the smaller state, using symmetry of the q-multinomial.
    if not a:
        return (1,)
    degree = (sum(a)**2 - sum(x*x for x in a))//2
    row = [0]*(degree+1)
    offset = 0
    for i in range(len(a)-1, -1, -1):
        b = list(a)
        b[i] -= 1
        previous = tuple(sorted((x for x in b if x), reverse=True))
        for j, x in enumerate(distribution(previous)):
            row[j+offset] += x
        offset += a[i]
    return tuple(row)


def check(a):
    c = distribution(a)
    n = sum(a)
    total = factorial(n)//prod(factorial(x) for x in a)
    e2 = (n*n - sum(x*x for x in a))//2
    e3 = (sum(x**3 for x in a) - n**3 + 3*n*e2)//3
    assert sum(c) == total and len(c) == e2+1 and c == c[::-1]
    second = sum(x*(2*j-e2)**2 for j, x in enumerate(c))
    fourth = sum(x*(2*j-e2)**4 for j, x in enumerate(c))
    assert 3*second == total*((n+1)*e2-e3)
    loss = sum(v**4 for v in range(1, n+1))
    loss -= sum(v**4 for b in a for v in range(1, b+1))
    assert 120*(fourth*total - 3*second**2) == -16*loss*total**2
    if n % 2 and len(a) == 2:
        assert sum(c[::2]) - sum(c[1::2]) == comb(n//2, a[1]//2)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    edge()
    count = 0
    for size in range(2, 21):
        for parts in profiles(size, size-1):
            check(parts)
            count += 1
    print('Word counts, symmetry, variances and fourth cumulants:', count, 'profiles.')
