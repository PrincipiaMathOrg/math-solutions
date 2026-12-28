"""Exact finite checks for the endpoint counts and prime contributions.

Python 3.10+ standard library, with check_rays.py in the same directory.
The comparisons avoid floating point, including the two class square roots.
No inference from a finite sample to an asymptotic formula.
"""
from fractions import Fraction as F
from math import isqrt
from check_rays import H, factors, require, eligible, forms, divisors, unit_symbol


BASE = (4, 1, 2, 3)
LEVEL = (F(1, 4), F(1, 4), F(1, 4), F(1, 12))


def pure(u):
    return all(p % 4 == 1 for p, _ in factors(u))


def gap(s, u):
    """sqrt(B) times the gap on a candidate N=B*u^2."""
    b = BASE[s]
    return (H(b*u*u)/u-H(b))/2 + (F(1, 4*u) if s in (1, 2) else F(0))


def check_direct(limit=12000):
    """Use the literal centered floor sum for every positive modulus."""
    windows = [F(1, n) for n in (16, 25, 50, 100, 500)]
    direct = [[0]*4 for _ in windows]
    predicted = [[0]*4 for _ in windows]
    attained = []
    candidates = 0
    for n in range(1, limit+1):
        s = n % 4
        b = BASE[s]
        e = sum(isqrt(j*n) for j in range(1, n//4+1))-F(n*n-1, 12)-F((1-s)*n, 8)
        lhs = e*e*b
        rhs = LEVEL[s]**2*n
        require(e < 0 or lhs <= rhs, ("endpoint", n))
        if e > 0 and lhs == rhs:
            attained.append(n)
        u = isqrt(n//b)
        if n == b*u*u:
            require(s == 0 or u % 2 == 1, ("parity", n))
            require(LEVEL[s]-e/u == gap(s, u), ("normalized gap", s, u))
            for j, radius in enumerate(windows):
                predicted[j][s] += int(gap(s, u) <= radius)
            candidates += 1
        for j, radius in enumerate(windows):
            inside = e > 0 and lhs >= n*(LEVEL[s]-radius)**2
            direct[j][s] += int(inside)
            if inside:
                require(n == b*u*u, ("not a candidate", n, radius))
    require(attained == [3, 4] and direct == predicted, ("counts", attained, direct, predicted))
    require(gap(0, 2) == F(3, 8) and gap(1, 3) == F(5, 36), "normalizations")
    print("EXACT floors through", limit, "candidates", candidates, "attained", attained)
    print("EXACT counts for sqrt(B) gap <=", [str(r) for r in windows], direct)


def prime_parts(limit=2000):
    """Classify the old square terms and each new discriminant for u=p."""
    count = parity = 0
    for p in range(5, limit+1, 2):
        if factors(p) != ((p, 1),):
            continue
        for s, b in enumerate(BASE):
            old = sum(forms(c)*(p+1-unit_symbol(-c, p)) for c in divisors(b) if eligible(c))
            new = sum((forms(c*p) for c in divisors(b) if eligible(c*p)), F(0))
            require(H(b*p*p) == old+new, ("one prime", s, p))
            if s in (1, 2):
                expected = forms(p) if p % 4 == 3 else F(0)
            elif s == 3:
                expected = forms(p if p % 4 == 3 else 3*p)
            elif p % 4 == 1:
                expected = forms(4*p)
            else:
                chi2 = unit_symbol(-p, 2)
                expected = (3-chi2)*forms(p)
                require(new/forms(4*p) == 1+F(1, 2-chi2), ("2-adic profile", p))
                shift = F(1, 4*p)
                g1 = gap(1, p)
                require(gap(0, p) == (3-chi2)*(g1-shift)+2*shift,
                        ("class zero comparison", p))
                require(gap(3, p) == g1-F(1+2*unit_symbol(-3, p), 12*p),
                        ("class three comparison", p))
                parity += 1
            require(new == expected, ("prime class", s, p))
            count += 1
    print("EXACT one-prime expansions", count, "including dyadic mixtures", parity)


def finite_peaks(limit=2000):
    rows = []
    for s, b in enumerate(BASE):
        values = [(gap(s, u), u) for u in range(1, limit+1, 1 if s == 0 else 2)]
        def baseline(u):
            return pure(u) if s in (1, 2) else u == 1
        base = [(g, u) for g, u in values if baseline(u)]
        other = [(g, u) for g, u in values if not baseline(u)]
        for g, u in values:
            require(g >= 0 and (g == 0) == (s in (0, 3) and u == 1), ("gap", s, u))
            require((H(b*u*u) == u*H(b)) == baseline(u), ("baseline", s, u))
            if s == 2:
                require(g == gap(1, u), ("paired classes", u))
        nearest = min(other)
        among_primes = min((g, u) for g, u in other if factors(u) == ((u, 1),))
        require(nearest == among_primes, ("finite nearest", s, nearest, among_primes))
        rows.append((s, len(base), sum(g <= F(1, 16) for g, _ in other),
                     nearest[1], str(nearest[0])))
    print("EXACT cutoff", limit, "class, baseline, other within scaled 1/16, u, scaled gap")
    for row in rows:
        print(*row)


def check_cofactors(limit=20000):
    """Direct counts against the expansion in large primes with multiplicities."""
    semigroup = [v for v in range(1, limit+1) if pure(v)]
    from bisect import bisect_right
    def count_restricted(bound, primes, start=0):
        ans = bisect_right(semigroup, bound)
        for j in range(start, len(primes)):
            p = primes[j]
            if p > bound:
                break
            ans += count_restricted(bound//p, primes, j)
        return ans
    counts = []
    for y in (2, 7, 13, 32, 101, 499, 997, 3000):
        primes = [p for p in range(y+1, limit+1) if p%4 == 3 and factors(p) == ((p, 1),)]
        direct = sum(all(p%4 == 1 or p > y for p, _ in factors(u))
                     for u in range(1, limit+1, 2))
        require(count_restricted(limit, primes) == direct, ("semigroup", y))
        counts.append(direct)
    print("EXACT semigroup through", limit, "base", len(semigroup), "sieved", counts)


if __name__ == "__main__":
    check_direct()
    prime_parts()
    finite_peaks()
    check_cofactors()
