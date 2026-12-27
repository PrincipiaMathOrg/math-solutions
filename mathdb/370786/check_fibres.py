"""Finite checks for Fibres, Python 3.10+, standard library only.

Place check_moments.py next to this file. The two form enumerations use
integer arithmetic. The local enumeration scans each prime separately.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from math import gcd, isqrt, prod

from check_moments import (Q, character, divisors, factor, fundamental,
                           moments, primitive, require, root_profile)


def sq(n):
    return prod(p**(e//2) for p, e in factor(n))


def geometric(p, j):
    return (p**j-1)//(p-1)


def conductor(n, d, r):
    m = n//abs(d)
    k = Q(1, m**(r-1))
    for p, e in factor(m):
        j, u = e//2, p**(2*r-1)
        k *= (geometric(u, j+1)
              - character(d, p)*p**(r-1)*geometric(u, j))
    return k


@cache
def fields(n):
    return tuple(d for f in divisors(n) for d in (f, -f)
                 if d % 4 in (0, 1) and fundamental(d) == (d, 1))


def naive_forms(n):
    """Discriminant -n, n positive and 0 or 3 modulo 4."""
    result = set()
    for a in range(1, isqrt(n//3)+1):
        for b in range(1-a, a+1):
            if (b+n) % 2:
                continue
            c, rem = divmod(b*b+n, 4*a)
            if not rem and c >= a and (c != a or b >= 0) and gcd(a, b, c) == 1:
                result.add((a, b, c))
    return result


@cache
def hstar(n):
    return Q(len(naive_forms(n)), {3: 3, 4: 2}.get(n, 1))


def class_sum(n):
    return sum((hstar(d) for d in divisors(n) if d % 4 in (0, 3)), Q(0))


def unit_sum(n, c):
    """Sum over unit inputs x modulo n, normalized by n."""
    if n == 1:
        return Q(0)
    phi = prod((p-1)*p**(e-1) for p, e in factor(n))
    total = Q(phi, 2)
    for d in fields(n):
        if d >= 0:
            continue
        total -= character(d, c)*hstar(-d)*prod(
            1-character(d, p) for p, _ in factor(n) if d % p)
    return total


def first_by_denominators(n, c):
    value = Q(0)
    for D in divisors(n):
        if D == 1:
            continue
        q = n//D
        if any(e % 2 and D % p == 0 for p, e in factor(q)):
            continue
        g = prod(p**e for p, e in factor(q) if D % p)
        value += sq(q)*unit_sum(D, c*pow(g, -1, D) % D)
    return value


def check_twists(limit, order):
    total, exact, all_twists, equality_rows = 0, 0, 0, 0
    for n in range(1, limit+1):
        units = [j for j in range(1, n+1) if gcd(j, n) == 1]
        squares = {j*j % n for j in units}
        signed = squares | {(-x) % n for x in squares}
        require(len(fields(n))*len(squares) == len(units), ("square index", n))
        m = root_profile(n)
        rows = {}
        for r in range(1, order+1):
            parity = (-1)**r
            rows[r] = {d: primitive(d, order)[r]*conductor(n, d, r)
                       for d in fields(n) if (d > 0) == (parity == 1)}
        energy = [Q(0) for _ in range(order+1)]
        for c in units:
            total += 1
            # Compute the multiset directly, without the conductor formulas.
            raw = [0]*n
            for k in range(n):
                raw[(c*k*k) % n] += 1
            require(all(raw[c*i % n] == count for i, count in enumerate(m)),
                    ("rotation of root profile", n, c))
            R, B = moments(enumerate(raw), n, order)
            require(first_by_denominators(n, c) == R[1], ("denominators", n, c))
            direct = Q(sum(c*x*x % n for x in units), n)
            require(unit_sum(n, c) == direct, ("unit formula", n, c))
            for r in range(1, order+1):
                rhs = sum((character(d, c)*v for d, v in rows[r].items()), Q(0))
                value = B[r]+(Q(sq(n), 2) if r == 1 else Q(0))
                require(value == rhs, ("conductor", n, c, r, rhs, value))
                energy[r] += value**2
                bound = abs(sum(rows[r].values(), Q(0)))
                equality = (c % n in signed or (r % 2 == 1 and (-1) % n in squares))
                require(abs(value) <= bound and (abs(value) == bound) == equality,
                        ("sharpness", n, c, r))
                equality_rows += int(equality)
                exact += 1
        for r in rows:
            require(energy[r]/len(units) == sum(v*v for v in rows[r].values()),
                    ("mean square", n, r))
        for c in range(1, n+1):
            g = gcd(n, c)
            direct = sum((c*k*k) % n for k in range(n))
            reduced = sum(((c//g)*k*k) % (n//g) for k in range(n//g))
            require(direct == g*g*reduced, ("nonunit reduction", n, c))
            all_twists += 1
    print(f"{total} unit twists, {exact} conductor identities and equality tests")
    print(f"{equality_rows} equality cases, {limit*order} exact second moments")
    print(f"{all_twists} common-factor reductions")


def sieve_forms(n):
    """Odd squarefree n = 3 mod 4. Return all forms and candidate counts."""
    A, u = isqrt(n//3), (n+1)//4
    roots, output = {1: [0]}, set()
    prime_trials = 0
    least = list(range(A+1))
    for d in range(2, isqrt(A)+1):
        if least[d] == d:
            for j in range(d*d, A+1, d):
                if least[j] == j:
                    least[j] = d
    for a in range(1, A+1):
        if a > 1:
            p, m = least[a], a
            while m % p == 0:
                m //= p
            r = a//m
            if a == p:
                roots[a] = [x for x in range(a) if (x*x+x+u) % a == 0]
                prime_trials += p
            elif m == 1:
                old = a//p
                roots[a] = []
                for x in roots[old]:
                    if (2*x+1) % p == 0:
                        require(n % p == 0 and n % (p*p) != 0, ("ramified", n, p))
                        continue
                    j = (-((x*x+x+u)//old)*pow(2*x+1, -1, p)) % p
                    roots[a].append(x+old*j)
            else:
                inv = pow(r, -1, m)
                roots[a] = [x+r*((y-x)*inv % m) for x in roots[r] for y in roots[m]]
        require(len(roots[a]) == len(set(roots[a])), ("duplicate root", n, a))
        for x in roots[a]:
            b = 2*x+1
            if b > a:
                b -= 2*a
            c, rem = divmod(n+b*b, 4*a)
            require(rem == 0 and -a < b <= a and gcd(a, b, c) == 1,
                    ("sieve", n, a, b, c))
            if a <= c and (a != c or b >= 0):
                output.add((a, b, c))
    count = sum(len(row) for row in roots.values())
    independent = 0
    for a in range(1, A+1):
        value = 1
        for p, e in factor(a):
            if p == 2:
                value *= 2 if n % 8 == 7 else 0
            elif n % p == 0:
                value *= int(e == 1)
            else:
                value *= 1+character(-n, p)
        independent += value
    require(count == independent, ("product formula", n, count, independent))
    return output, count, prime_trials


def quarter(n):
    return Q(sum(isqrt(j*n) for j in range(1, n//4+1)))-Q(n*n-1, 12)


def jacobi(x, n):
    """Euclidean computation with positive odd denominator."""
    require(n > 0 and n % 2 == 1, ("Jacobi denominator", n))
    value = 1
    x %= n
    while x:
        while x % 2 == 0:
            x //= 2
            if n % 8 in (3, 5):
                value = -value
        if x % 4 == n % 4 == 3:
            value = -value
        x, n = n % x, x
    return value if n == 1 else 0


def check_inversion(n, show=False):
    require(n % 4 == 3 and sq(n) == 1, ("discriminant", n))
    ds = divisors(n)
    A = isqrt(n//3)
    H = hstar(n)
    sieved, candidates, prime_trials = sieve_forms(n)
    require(sieved == naive_forms(n), ("forms", n))
    half = sum(jacobi(j, n) for j in range(1, (n+1)//2))
    require(Q(half, 2-jacobi(2, n)) == H, ("half sum", n))
    floor_sum = Q(0)
    residue_sum = Q(0)
    for d in ds:
        mu = (-1)**len(factor(n//d))
        floor_sum += mu*(Q(1-d, 2)*int(d % 4 == 3)-2*quarter(d))
        R = 2*sum(j*j % d for j in range(1, (d+1)//2))
        residue_sum += mu*(Q(d-1, 2)-Q(R, d))
    require(floor_sum == residue_sum == H, ("inversion", n, H, floor_sum, residue_sum))
    floors = sum(d//4 for d in ds)
    residues = sum((d-1)//2 for d in ds)
    require(4*floors == sum(ds)-2*len(ds), ("floor cost", n))
    require(2*residues == sum(ds)-len(ds), ("residue cost", n))
    if show:
        print(n, H, floors, residues, (n-1)//2, A*(A+1)//2, candidates, prime_trials)


def profile(n=72):
    counts = Counter(Q(k*k % n, n) for k in range(n))
    for d in sorted({q.denominator for q in counts}):
        print("D =", d, sorted((x.numerator, c) for x, c in counts.items()
                               if x.denominator == d))


def main():
    parser = ArgumentParser()
    parser.add_argument("--bound", type=int, default=192)
    parser.add_argument("--order", type=int, default=6)
    parser.add_argument("--forms", type=int, default=3000)
    args = parser.parse_args()
    require(min(args.bound, args.order, args.forms) > 0, "positive limits only")
    profile()
    check_twists(args.bound, args.order)
    tests = 0
    for n in range(3, args.forms+1, 4):
        if sq(n) != 1:
            continue
        check_inversion(n)
        tests += 1
    print(f"{tests} discriminants through {args.forms} checked by five methods")
    print("n h* floors residues Jacobi pairs sieve prime-trials")
    for n in (3, 15, 23, 231, 3003, 10007, 15015, 65535):
        check_inversion(n, True)
    print("Finite comparisons passed")


if __name__ == "__main__":
    main()
