"""Finite identities and illustrative quadrature for PrimeTails.

Use Python 3.10 or later. All combinatorial checks use integers or fractions.
The printed quadrature is a comparison of numerical approximations only.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import exp, fsum, gcd, prod, tanh


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def local(n, q):
    """Kronecker symbol at a prime denominator."""
    if q == 2:
        return (0, 1, 0, -1, 0, -1, 0, 1)[n % 8]
    x = pow(n, (q-1)//2, q)
    return -1 if x == q-1 else x


def log_coefficients(n):
    """Trapezoidal quadrature after u=exp(v), extrapolated at v=0."""
    def trap(j, m):
        def integrand(i):
            v = i / m
            result = tanh(exp(-v)) * (-v)**j
            if v <= 5:
                result -= 2 * v**j / (1+exp(2*exp(v)))
            return result
        return (integrand(0)/2 + fsum(integrand(i) for i in range(1, 64*m+1))) / m
    a, b, c = ((4*trap(j, 2*n)-trap(j, n))/3 for j in range(3))
    d = b + a*a/2
    f = c + a*b + a**3/6
    return a, 1-d, 2-2*d-a*d-f+d*d/2


def check_constants():
    values = log_coefficients(128)
    second = log_coefficients(512)
    target = (0.8187801402, 1.6594744198, 2.8358937028)
    require(max(abs(a-b) for a, b in zip(values, second)) < 1e-10, "mesh check")
    require(max(abs(a-b) for a, b in zip(second, target)) < 6e-11, "constant check")
    print("NUMERICAL A0, beta1, beta2", *(format(t, ".10f") for t in second))


def check_reduced():
    primes = (2, 3, 5, 7, 11)
    q = 8*prod(primes[1:])
    checks = omissions = 0
    for a in (1, 3):
        reduced = [n for n in range(a, q, 4) if gcd(n, q) == 1]
        for d in (-12, -4, -3, -1, 1, 5, 8, 12, 20, 28):
            if d*a % 4 not in (0, 1):
                continue
            free = tuple(p for p in primes if d % p)
            table = Counter(tuple(local(d*n, p) for p in free) for n in reduced)
            require(len(table) == 2**len(free) and len(set(table.values())) == 1,
                    ("reduced", a, d))
            zeta = prod(Fraction(p*p, p*p-1) for p in free)
            for signs in table:
                x = prod(Fraction(p, p-s) for p, s in zip(free, signs))
                y = prod(Fraction(p, p+s) for p, s in zip(free, signs))
                require(x*y == zeta, "reversed product")
                checks += 1
        for omit in primes[1:]:
            qprime = q//omit
            while qprime < q:
                qprime *= 2
            require(q <= qprime < 2*q, "size of padded modulus")
            free = tuple(p for p in primes if p != omit)
            classes = Counter(tuple(local(n, p) for p in free)
                              for n in range(a, qprime, 4) if gcd(n, qprime) == 1)
            require(len(classes) == 2**len(free) and len(set(classes.values())) == 1,
                    ("padded", omit, a))
            # A real character involving omit sums to zero on each projected fibre.
            signed = Counter()
            for n in reduced:
                key = tuple(local(n, p) for p in free)
                signed[key] += local(n, omit)
            require(len(signed) == len(classes) and not any(signed.values()), "bias")
            omissions += len(signed)
    print("EXACT reversed products", checks, "projected fibres", omissions)


def check_full():
    """Full-period moments versus expectations over independent local variables."""
    primes = (3, 5, 7, 11)
    q = prod(primes)
    weights = [q//p for p in primes]

    def total(signs):
        return sum(w*s for w, s in zip(weights, signs))
    model = Counter()
    for signs in product((-1, 0, 1), repeat=len(primes)):
        model[total(signs)] += prod(1 if s == 0 else (p-1)//2
                                    for p, s in zip(primes, signs))
    observed = Counter(total([local(-4*n, p) for p in primes]) for n in range(q))
    require(model == observed and sum(model.values()) == q, "all residue classes")
    for k in range(1, 9):
        mean = Fraction(sum(n**(2*k)*m for n, m in model.items()), q)
        bound = prod(range(1, 2*k, 2))*sum(w*w for w in weights)**k
        require(mean <= bound, ("even moment", k))
    print("EXACT full period", q, "even moments through", 2*k)


if __name__ == "__main__":
    check_reduced()
    check_full()
    check_constants()
