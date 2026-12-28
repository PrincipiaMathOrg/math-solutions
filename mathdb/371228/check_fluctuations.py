"""Finite checks for Sections 7 and 8 of Fluctuations.pdf. Python 3.10+.

Integer and rational arithmetic only. These tests check local identities and
bounds on finite ranges. They do not verify distributional limit arguments.
"""
from fractions import Fraction as F
from math import lcm, prod


def require(condition, *context):
    if not condition:
        raise ArithmeticError(context)


def valuation(n, p):
    if not n:
        return None
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def ram(p, a, z):
    """Normalized Ramanujan sum at p^a."""
    n = p**a
    if z % n == 0:
        return F(1)
    if z % (n // p) == 0:
        return F(-1, p-1)
    return F(0)


def symbol(u, p):
    require(u % p, "nonunit", u, p)
    return 1 if pow(u, (p-1)//2, p) == 1 else -1


def cut_average(p, a, d, q, y):
    """Equation (40) by summation. Multiplication by the unit 2 is harmless."""
    n = p**a
    total = 0
    for x in range(n):
        z = ((q+d*d)*x*x - 2*d*x*y + y*y) % n
        total += (p-1 if z == 0 else -1 if z % (n//p) == 0 else 0)
    return F(total, n*(p-1))


def cut_formula(p, a, d, q, y):
    """Linear support and the two quadratic cases of equation (44)."""
    g = valuation(q+d*d, p)
    if g is None or a <= g:
        return ram(p, a, y*y) if d*y % p**a == 0 else F(0)
    if d*y % p**g:
        return F(0)
    kappa = valuation(q, p)
    j = a-g
    if not y:
        return F(0) if j % 2 else F(1, p**(j//2))
    v = kappa-g + 2*valuation(y, p)
    require(v >= 0, "nonintegral constant", p, a, d, q, y)
    if j % 2 == 0:
        return ram(p, a, p**v) / p**(j//2)
    if v != a-1:
        return F(0)
    return F(symbol(-(q//p**kappa), p), p**((j-1)//2)*(p-1))


def differences(vals):
    return [vals[0]] + [b-a for a, b in zip(vals, vals[1:])]


def check_cut_operators():
    tests = cases = 0
    for p, max_a in ((3, 5), (5, 4), (7, 3)):
        pairs = set()
        for e in range(4):
            for du in (1, 2):
                d = p**e * du
                pairs.update((d, p**k*u) for k in range(5) for u in range(1, p))
                # Include exact cancellation and large valuations of q+d^2.
                pairs.update((d, 2*p**g*u-d*d) for g in range(7) for u in (1, 2))
                pairs.add((d, -d*d))
        for d, q in sorted(pairs):
            if not q:
                continue
            for a in range(1, max_a+1):
                vals = []
                for r in range(a+1):
                    y = 0 if r == a else p**r
                    h = cut_average(p, a, d, q, y)
                    require(h == cut_formula(p, a, d, q, y), "H", p, a, d, q, y, h)
                    vals.append(h)
                    tests += 1
                coeff = differences(vals)
                bound = F(1) if a == 2 else F(p+1, p-1)
                require(sum(map(abs, coeff)) <= bound, "variation", p, a, d, q)
                if a == 1:
                    if (q+d*d) % p:
                        c = F(symbol(-q, p), p-1) if q % p else F(0)
                        wanted = [c, -c]
                    elif d % p:
                        wanted = [F(0), F(1)]
                    else:
                        wanted = [F(-1, p-1), F(p, p-1)]
                    require(coeff == wanted, "level one", p, d, q, coeff, wanted)
                cases += 1
    require((tests, cases) == (10650, 3060), "unexpected range", tests, cases)
    print("PASS", tests, "cut averages and", cases, "operator checks")


def check_bounds():
    primes = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
    partial = prod(1+F(2*p+1, p*(p*p-p-1)) for p in primes)
    require(partial < F(182, 100), partial)
    # exp(3/62) <= 1/(1-3/62), by the two power series.
    require(partial*F(62, 59) < F(192, 100), "product tail")
    # Bound the tail on page 43, using x >= 3^(-3/2).
    x = F(1925, 10000)
    require(x*x*27 > 1 and x*(3-x)/(1-x)**2 < F(84, 100), "odd tail")
    print("PASS rational product bound and jump tail bound")


def check_signs():
    for ks, count in ((range(1, 6), 32), (range(1, 7), 48),
                      ([2**j for j in range(8)], 256)):
        modulus = lcm(*(4*k for k in ks))
        signs = {tuple((-1)**(d//(2*k)) for k in ks)
                 for d in range(1, modulus, 2)}
        require(len(signs) == count, ks, len(signs))
        print("PASS", count, "patterns for", list(ks))


def check_jump_two():
    """Sum the 2-adic average before using the recurrence on page 41."""
    tests = 0
    for a in range(8):
        n, m = 2**(a+5), 2**(a+2)
        k = a//2
        for A in (1, 9, 25):
            inv = pow(A, -1, n)
            for q in range(3, 24, 4):
                D = q+2*A
                for u in range(2*m):
                    total = 0
                    for y in range(m):
                        z = 8*D*y*y - 8*u*y + inv*u*u
                        total += 2*(z % n == 0) - (z % (n//2) == 0)
                    got = F(total, m)
                    want = F(0)
                    if a % 2 == 0 and u % 2**(k+2) == 0:
                        want = F((-1)**(u//2**(k+2)), 2**(k+1))
                    require(got == want, "C", a, A, q, u, got, want)
                    tests += 1
    require(tests == 36720, tests)
    for m in range(1, 100, 2):
        got = sum((F(1, 2) if z in (0, m) else F(1))
                  * (1 if 2*z < m else -1)*(-1)**z for z in range(m+1))
        require(got == (-1)**((m-1)//2), "alternating endpoints", m)
    print("PASS", tests, "averages at two and 50 alternating sums")


def odd_jump_weight(p, a, d, q):
    """Evaluate the signed local coefficient on page 42 directly."""
    A = d*d
    D = q+2*A
    level = a+2*valuation(d, p)
    vals = []
    for j in range(level+1):
        z = p**j
        avg = sum((ram(p, level, A*D*x*x-4*A*z*x+2*z*z)
                   for x in range(p**a)), F(0)) / p**a
        vals.append(avg)
    return sum(b*(-1)**((p**(level-j)-1)//2)
               for j, b in enumerate(differences(vals)))


def check_jump_odd():
    tests = 0
    for p in (3, 5, 7):
        for d, choices in ((1, (1, 2, p, p*p, -2, p-2, p*p-2)),
                           (p, (1, 2, p+1))):
            for q in choices:
                g = valuation(q+2*d*d, p) if d == 1 else 0
                for a in range(5):
                    w = odd_jump_weight(p, a, d, q)
                    if g is None or a <= g:
                        require(w == (-1)**((d-1)//2), "initial", p, a, d, q, w)
                    else:
                        j = a-g
                        require(w*w*p**j <= (2*j+1)**2, "bound", p, a, d, q, w)
                    tests += 1
    for p, d, want in ((3, 1, [1, 1, -1]), (3, 3, [-1, 1]),
                       (5, 1, [1, 0]), (7, 1, [1, F(1, 3)])):
        got = [odd_jump_weight(p, a, d, 1) for a in range(len(want))]
        require(got == want, p, d, got, want)
    print("PASS", tests, "odd jump bounds and four explicit initial lists")


if __name__ == "__main__":
    check_cut_operators()
    check_bounds()
    check_signs()
    check_jump_two()
    check_jump_odd()
