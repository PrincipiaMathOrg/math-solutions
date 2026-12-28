"""Exact checks for the columns, local factors and ranks in Rays.

Python 3.10+, standard library and check_rays.py in the same directory.
Rows are scaled by sqrt(A_i), columns by 1/sqrt(b), throughout.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt, prod
from check_rays import (H, divisors, eligible, factors, kernel, primitive_term,
                        require, symbol, unit_symbol)


def support(n):
    return frozenset(p for p, _ in factors(n))


def powerset(primes):
    primes = sorted(primes)
    for mask in product((0, 1), repeat=len(primes)):
        yield frozenset(p for bit, p in zip(mask, primes) if bit)


def rank(columns):
    """Fractional column reduction, skipping all zero columns."""
    basis = {}
    for col in columns:
        v = list(map(F, col))
        for i in sorted(basis):
            if v[i]:
                v = [x-v[i]*y for x, y in zip(v, basis[i])]
        if any(v):
            pivot = next(i for i, x in enumerate(v) if x)
            basis[pivot] = [x/v[pivot] for x in v]
    return len(basis)


def correction(c, frozen):
    b = kernel(c)
    return prod(1-F(unit_symbol(-b, p)*bit, p)
                for p, bit in frozen.items() if c % p == 0 and b % p)


def column(bases, b, sign, frozen, outside=None):
    def weight(c):
        return isqrt(c//b)*correction(c, frozen)
    return tuple(sum((weight(c) for c in divisors(a)
                      if kernel(c) == b and eligible(c, sign) and
                      (outside is None or support(c)-frozen.keys() == outside)), F())
                 for a in bases)


def bits(e, primes):
    return {p: unit_symbol(e, p) for p in primes}


def square_factor(c, q):
    return prod(1+(1-unit_symbol(-c, p))*sum(F(1, p**j) for j in range(1, a+1))
                for p, a in factors(q))


def decomposition(bases, q):
    """Use orders, without any floating approximation to an L-value."""
    primes = support(2*prod(bases))
    require(gcd(q, prod(primes)) == 1, ("primes", q))
    total = [F(0) for _ in bases]
    coeffs = 0
    divs = sorted({c for a in bases for c in divisors(a)})
    for e in divisors(q*q):
        square = isqrt(e)**2 == e
        if square and e > 1:
            continue
        sign = 1 if e % 4 == 1 else -1
        tau = bits(e, primes)
        for b in sorted({kernel(c) for c in divs if eligible(c, sign)}):
            values = []
            for c in divs:
                if kernel(c) != b or not eligible(c, sign):
                    continue
                w = isqrt(c//b)*correction(c, tau)
                val = (primitive_term(c)*(square_factor(c, q)-1) if square
                       else primitive_term(c*e)/q)
                values.append(val/w)
            require(len(set(values)) == 1 and values[0] >= 0,
                    ("nonnegative common multiplier", q, e, b, values))
            col = column(bases, b, sign, tau)
            total = [old+values[0]*x for old, x in zip(total, col)]
            coeffs += 1
    exact = [H(a*q*q)/q-H(a) for a in bases]
    require(total == exact, ("decomposition", q, total, exact))
    return coeffs


def matrix_test(bases, expected=None):
    T = sorted(support(2*prod(bases)))
    bs = sorted({kernel(c) for a in bases for c in divisors(a)})
    W, C = [], []
    for sign, b in product((1, -1), bs):
        w = [column(bases, b, sign, dict(zip(T, tau)))
             for tau in product((1, -1), repeat=len(T))]
        c = [column(bases, b, sign, {}, R) for R in powerset(T)]
        require(rank(w) == rank(c) == rank(w+c), ("span", sign, b))
        W.extend(w)
        C.extend(c)
    rw = rank(W)
    require(rw == rank(C) == rank(W+C), ("rank", bases))
    if expected is not None:
        require(rw == expected, ("full grid", rw, expected))
    return len(bases), len(W), len(C), rw



def walsh_test(T, frozen):
    """Check the independence proof on a finite matrix of sign evaluations."""
    T, frozen = frozenset(T), frozenset(frozen)
    params = [(prod(b), R) for b in powerset(T) for R in powerset(T-frozen)
              if b-frozen <= R]
    # One odd prime for every possible vector of (l/p), l in T.
    probes = {}
    for p in range(3, 2000, 2):
        if p not in T and factors(p) == ((p, 1),):
            probes[tuple(unit_symbol(l, p) for l in sorted(T))] = p
        if len(probes) == 2**len(T):
            break
    require(len(probes) == 2**len(T), ("probes", T))
    # Remove the positive factor K_R and the common 1/(dp).
    tests = [(d, p) for d in powerset(T-frozen) for p in probes.values()]
    matrix = [[0 if d & R else symbol(-b, prod(d)*p) for d, p in tests]
              for b, R in params]
    require(rank(matrix) == len(params), ("Walsh", T, frozen))
    return len(params), len(tests)


def fixed_sign_test():
    """On the three-row grid with primes 3 mod 8, the derivative adds rank."""
    bases = (1, 4, 16)
    a = column(bases, 1, -1, {2: -1})
    b = column(bases, 2, -1, {2: -1})
    extra = column(bases, 1, 1, {2: 1})
    require(a == (1, 4, 10) and b == (0, 0, 2),
            ("negative sign columns", a, b))
    require(extra == (0, 1, 3), ("positive sign column", extra))
    require(rank((a, b)) == 2 and rank((a, b, extra)) == 3,
            "rank change")
    # With 1 mod 8, b=2 also contributes to the mean but lies in the old span.
    require(column(bases, 2, 1, {2: 1}) == b, "extra b=2")
    print("EXACT frozen columns, singleton and full ranks", 2, 3)


def local_tests():
    """Verify the frozen symbols and the count of their lifts by CRT."""
    count = 0
    for modulus in (4, 8, 12, 20, 24, 40, 120):
        fixed = {p for p, _ in factors(modulus) if p != 2 or modulus % 8 == 0}
        for rho in range(1, modulus):
            if gcd(modulus, rho) > 1:
                continue
            for n in range(1, 41):
                L = 8*n*modulus//gcd(8*n, modulus)
                lifts = [x for x in range(rho, L, modulus) if gcd(x, L) == 1]
                actual = sum(symbol(x, n) for x in lifts)
                b = kernel(n)
                expected = len(lifts)*symbol(rho, b) if support(b) <= fixed else 0
                require(actual == expected, ("lifts", modulus, rho, n))
                count += 1
    print("EXACT symbol averages", count)


def main():
    bases = (1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 25,
             27, 32, 36, 45, 48, 60, 64, 80, 90, 120, 180, 240, 360)
    samples = [q for q in range(1, 80) if gcd(q, 30) == 1] + [121, 143, 169]
    count = sum(decomposition(bases, q) for q in samples)
    print("EXACT cone rows", len(bases)*len(samples), "common multipliers", count)
    print("EXACT matrix sizes and rank", *matrix_test(bases))
    for odd in ((), (3,), (3, 5), (3, 5, 7)):
        grid = [(2**a*prod(J))**2 for a in range(3) for J in powerset(odd)]
        print("EXACT grid sizes and rank", *matrix_test(grid, 3*2**len(odd)))
    T = (2, 3, 5)
    for frozen in ((), (2,), (3, 5), T):
        print("EXACT Walsh pairs and probes", frozen, *walsh_test(T, frozen))
    fixed_sign_test()
    local_tests()


if __name__ == "__main__":
    main()
