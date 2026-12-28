"""Finite arithmetic checks for JointExtremes.pdf, using only Python 3.10+.

The modular ranks certify lower bounds over Q. The group actions and step
checks use exact rational arithmetic. No finite test proves a limit theorem.
"""
from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt, lcm

from check_fluctuations import cut_average, differences, require, symbol


def wave(k, x):
    return 1 - 2 * (x // (2*k) % 2)


def second(f):
    return [a-2*b+c for a,b,c in zip(f, f[1:], f[2:])]


def rank(rows, p=1009):
    pivots = {}
    for original in rows:
        row = list(original)
        for i in range(len(row)):
            if row[i] % p == 0:
                continue
            if i in pivots:
                q = row[i] % p
                row = [(x-q*y) % p for x,y in zip(row, pivots[i])]
            else:
                iv = pow(row[i], -1, p)
                pivots[i] = [(iv*x) % p for x in row]
                break
    return len(pivots)


def ranks():
    r = 64
    m = lcm(*(4*k for k in range(1, r+3)))
    fs = [[wave(k, x) for k in range(1, r+3)]
          for x in range(1, 3001, 2) if gcd(m, x) == 1]
    require(all(f[0] == f[2] for f in fs), "1 and 3")
    require(rank(fs) == r+1, "square waves")
    require(rank(map(second, fs)) == r, "second differences")
    # Initial columns of the independent list remain independent for all
    # shorter lists, and every sampled unit is also a unit at those periods.
    print("PASS ranks 65 and 64 on", len(fs), "units (covers r=1,...,64)")


def factors():
    tests = 0
    for p, last in ((5, 5), (7, 4), (11, 3)):
        for d in (1, 3, 13):
            signs = set()
            for q in range(1, p):
                if (q+d*d) % p == 0:
                    continue
                lam = symbol(-q, p)
                signs.add(lam)
                for a in range(1, last+1):
                    values = [cut_average(p, a, d, q, p**j) for j in range(a+1)]
                    # At each level group the terms by formal powers of P_p.
                    coeff = [x/p**a for x in reversed(differences(values))]
                    expected = [Q(0)]*(a+1)
                    m = a//2
                    if a % 2:
                        c = Q(lam, p**(3*m+1)*(p-1))
                        expected[m], expected[m+1] = -c, c
                    else:
                        expected[m] = Q(1, p**(3*m))
                    require(coeff == expected, "local series", p, a, q, d)
                    tests += 1
            require(signs == {-1, 1}, "both local signs", p, d)
    print("PASS", tests, "formal local coefficients by exact averaging")


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n)+1))


def band_prime(w, beta, u, modulus):
    p = int(w)+1
    p += (u-p) % modulus
    while p < beta*w:
        if prime(p):
            return p
        p += modulus
    raise ArithmeticError(("empty band", w, u))


def local_action(table, p, lam, modulus):
    """Apply the whole infinite geometric series on a finite group."""
    h = 1
    while pow(p, h, modulus) != 1:
        h += 1
    step = Q(lam, p*(p-1))
    geom = Q(1, p**3)
    weights = [geom**k/(1-geom**h) for k in range(h)]
    # P^h=I, so collect the two terms from each signed perturbation.
    weights = [(1-step)*v+step*weights[k-1] for k,v in enumerate(weights)]
    return {x: tuple(sum(w*table[x*pow(p,k,modulus) % modulus][j]
                         for k,w in enumerate(weights)) for j in (0,1))
            for x in table}


def steering():
    b, beta = Q(11,10), Q(51,50)
    require(Q(96,100) < 1/beta**2 and Q(12,10) < 2/b**2, "margins")
    modulus = 48
    f = {x: second([wave(k,x) for k in range(1,5)])
         for x in range(modulus) if gcd(x,modulus) == 1}
    u, v = next((x,y) for x,y in product(f,repeat=2)
                if f[x][0]*f[y][1] != f[x][1]*f[y][0])
    (a,c), (bb,d) = f[u], f[v]
    det = a*d-bb*c
    initial = {x: (Q(d*i-bb*j,det), Q(a*j-c*i,det)) for x,(i,j) in f.items()}
    require(initial[u] == (1,0) and initial[v] == (0,1), "basis")
    P = 100_000
    bands = []
    for i in range(16):
        w = P*b**i
        ps = [band_prime(w,beta,x,modulus) for x in (u,v)]
        require(all(Q(96,100) < w*w/(p*(p-1)) < Q(11,10) for p in ps), w)
        bands.append((w, ps))
    tests = 0
    for t in product((-1,0,1), repeat=2):
        z = tuple(Q(x,P*P) for x in t)
        state = initial
        for w, ps in bands:
            old = state[1]
            signs = [1 if x >= y else -1 for x,y in zip(z,old)]
            for p, lam in zip(ps, signs):
                state = local_action(state,p,lam,modulus)
            for j, p in enumerate(ps):
                err = state[1][j]-old[j]-Q(signs[j],p*(p-1))
                require(abs(err)*w*w <= Q(1,10), "perturbation", w, j)
                require(abs(z[j]-state[1][j])*(b*w)**2 <= 2, "tracking", w, j)
            tests += 1
    print("PASS", tests, "two-coordinate steps, 9 targets, 16 prime bands")


if __name__ == "__main__":
    ranks()
    factors()
    steering()
