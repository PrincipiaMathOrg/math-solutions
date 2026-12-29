"""Independent finite checks for PowerRanks. Python 3.10+, standard library."""
from collections import defaultdict
from itertools import product
from math import comb, isqrt


def require(ok, *details):
    if not ok:
        raise ArithmeticError(details)


def power_counts():
    # Literal exponential bases, including Gaussian pairs for v.
    inputs = {
        'u': [(1, 1), (2, 1), (3, 1), (6, -1)],
        'v': [((1, 0), 1), ((2, 0), 1), ((3, 3), 1), ((3, -3), 1),
              ((6, 6), -1), ((6, -6), -1)],
        'w': [(1, 1), (2, 1), (3, 1), (6, -1), (15, 1), (30, -1),
              (9375, 1), (18750, -1)]}
    powers = {'u': {1: 1}, 'v': {(1, 0): 1}, 'w': {1: 1}}
    for m in range(1, 25):
        for name, terms in inputs.items():
            q = defaultdict(int)
            for x, a in powers[name].items():
                for y, b in terms:
                    if name == 'v':
                        z = (x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0])
                    else:
                        z = x*y
                    q[z] += a*b
            powers[name] = {z: c for z, c in q.items() if c}
        u, v, w = (len(powers[name]) for name in ('u', 'v', 'w'))
        if m == 1:
            require((u, v, w) == (4, 6, 8))
        else:
            e, a = int(m % 2 == 0), int(isqrt(m)**2 == m)
            require(v == 4*u-6*(m+1)+2*e+2*a, 'v', m, v)
            p = 2*w-20*(m+1)+6*e
            require(p == (5*m-10)*u-4*a, 'w', m, w)
            if m >= 4:
                require(((p+4) % (5*m-10) == 0) == bool(a))
        if m in (1, 4, 9, 16, 24):
            print('M, R_u, R_v, R_w:', m, u, v, w)


def low_ranks():
    # Combine binomial coefficients in the group ring. At z^h = -1,
    # successive terms of one residue have opposite signs.
    for h in (2, 3, 4, 6):
        for m in range(1, 100):
            for sign in (1, -1) if h in (2, 3) else (1,):
                row = [0]*h
                for j in range(m+1):
                    row[j % h] += comb(m, j)*sign**(j//h)
                lost = int(sign == -1 and m >= h and (m-h) % 2 == 0)
                require(sum(x != 0 for x in row) == min(m+1, h)-lost, m, h)
            if h >= 3:
                reach = {x % h for x in range(-m, m+1)}
                require(len(reach) == min(2*m+1, h))
    for k in range(2, 31):
        exps = {0}
        for m in range(1, 61):
            exps = {i+j for i in exps for j in (0, 1, k)}
            require(len(exps) == comb(m+2, 2)-(comb(m-k+2, 2) if m >= k else 0))
    print('Rank-two sections through M=99, D_k through k=30 and M=60: OK')


# For the exact cyclotomic check use a vector of length 2*ell.
# Its two halves give coefficients of 1 and sqrt(2), respectively,
# each in powers 0,...,ell-1 of zeta. Multiplication is cyclic convolution.
# Because ell is odd prime and the two conjugations of sqrt(2) fix zeta,
# zero means that both halves are constant, by Phi_ell.
def zero(v, ell):
    return all(x == v[0] for x in v[1:ell]) and all(x == v[ell] for x in v[ell+1:])


def shifted(ell, root, radical):
    # Image of the basis under multiplication by zeta^root * sqrt(2)^radical.
    return [((i+root) % ell+ell*((i//ell+radical) % 2),
             2 if radical and i >= ell else 1) for i in range(2*ell)]


def add_factor(poly, factor, ell):
    result = {}
    for key, coeff in poly.items():
        for step, terms in factor:
            out = result.setdefault(key+step, [0]*(2*ell))
            for c, perm in terms:
                for b, val in enumerate(coeff):
                    if val:
                        loc, mul = perm[b]
                        out[loc] += c*mul*val
    return {key: v for key, v in result.items() if not zero(v, ell)}


def explicit_factors(d, ell, g):
    # The small degrees below allow base-64 packing without carrying.
    # Digits are a_0,...,a_(d-1), b (v_+), j (y), k (t).
    require(ell in (5, 7) and ell == 2*d+1)
    periods = [{pow(g, j, ell), -pow(g, j, ell) % ell} for j in range(d)]
    require(set().union(*periods) == set(range(1, ell)))
    y, t = 64**(d+1), 64**(d+2)
    C = 1000*ell**2
    A, B, F = [], [], []
    perm = [shifted(ell, k % ell, k//ell) for k in range(2*ell)]

    def cell(key, coeffs):
        return key, [(x, perm[b]) for b, x in coeffs.items() if x]

    for mask in product((0, 1), repeat=d):
        for b, binom in enumerate((1, 2, 1)):
            key = sum(x*64**i for i, x in enumerate(mask))+64**d*b
            A.append(cell(key, {0: binom}))
            v = defaultdict(int)
            # Direct numerator B in Section 6, no normalized formula.
            v[0] = 4*int(all(mask) and b == 1)+2*(1, -2, 1)[b]
            v[ell] = (-1, 0, 1)[b]
            for i, selected in enumerate(mask):
                if selected:
                    v[0] += binom
                    for exponent in periods[i]:
                        v[exponent] += binom*d
            B.append(cell(key, v))
            F.append(cell(key+y+2*t, v))
            F.extend(cell(key+y+k*t, {0: C*binom}) for k in (0, 1, 3, 4))
    return A, B, A+F


def power_cells(d, ell, g, full, limit):
    require(4*limit < 64)
    A, B, F = explicit_factors(d, ell, g)
    a_runs = f_runs = {0: [1]+[0]*(2*ell-1)}
    for m in range(1, limit+1):
        middle = add_factor(a_runs, B, ell)
        a_runs = add_factor(a_runs, A, ell)
        require(len(a_runs) == (m+1)**d*(2*m+1))
        candidates = [a for a in range(m+1) if a**d == m**(d-1)]
        require(len(candidates) == int(any(k**d == m for k in range(1, m+1))))
        holes = {sum(a*64**i for i in range(d))+m*64**d for a in candidates}
        require(set(middle) == set(a_runs)-holes, 'middle', d, m)
        if m <= full:
            f_runs = add_factor(f_runs, F, ell)
            require(len(f_runs) == (m+1)**(d+1)*(2*m+1)**2-len(holes), d, m)
            for j in range(m+1):
                for k in range(4*j+1):
                    offset = j*64**(d+1)+k*64**(d+2)
                    for key in a_runs:
                        missing = j == 1 and k == 2 and key in holes
                        require((offset+key in f_runs) == (not missing), d, m, j, k, key)
            print('Full support d, M, size:', d, m, len(f_runs))
        if holes:
            print('Unique hole d, M, a, b:', d, m, candidates[0], m)
    print('Direct products A^(M-1) B through M =', limit, 'for d =', d)


if __name__ == '__main__':
    power_counts()
    low_ranks()
    power_cells(2, 5, 2, 4, 12)
    power_cells(3, 7, 3, 3, 9)
