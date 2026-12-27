"""Finite checks for the transitions in Moments, Python 3.10+, stdlib.

Part one uses exact rational arithmetic. Part two uses double precision
quadrature and is a numerical diagnostic, not a certified error bound.
"""
from fractions import Fraction as Q
from itertools import product
from math import ceil, cos, exp, expm1, fsum, isfinite, log1p, pi, prod


def check(ok, data):
    if not ok:
        raise ArithmeticError(data)


def prime_patterns():
    """Exact indicator and pattern checks, including both sides of y."""
    primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    count = 0
    for y in (5, 8, 11, 16, 23, 30):
        base = tuple(int(p <= y) for p in primes)
        pcut = prod(Q(p, p-1) for p in primes if p <= y)
        for bits in product((0, 1), repeat=len(primes)):
            score = [sum((bp-hp)*Q(y, p)**a
                         for p, hp, bp in zip(primes, base, bits))
                     for a in (1, 2, 3)]
            check(score[0] >= score[1] >= score[2], (y, bits, score))
            ratio = prod(Q(p, p-1) for p, bp in zip(primes, bits) if bp)
            if ratio >= pcut:
                check(score[0] >= 0, ("upper inclusion", y, bits))
            count += 1
    print(f"{count} exact score comparisons on full sets of prime patterns")

    block = primes[2:8]
    q = 12
    # Check exact finite probabilities and the two comparisons used in the proof.
    samples = (271, 12345, 876543)
    for size in samples:
        hits, with_q = {}, {}
        for n in range(1, size+1):
            mask = sum(1 << j for j, p in enumerate(block) if n % p == 0)
            hits[mask] = hits.get(mask, 0)+1
            if n % q == 0:
                with_q[mask] = with_q.get(mask, 0)+1
        for mask in range(1 << len(block)):
            chosen = [p for j, p in enumerate(block) if mask & (1 << j)]
            others = [p for p in block if p not in chosen]
            P = prod(chosen)
            upper = Q(size, P)
            lower = size//(q*P) - sum(size//(q*P*p) for p in others)
            check(hits.get(mask, 0) <= upper, ("multiples", size, mask))
            check(with_q.get(mask, 0) >= lower, ("union", size, mask))
    print(f"{len(samples)*(1 << len(block))} exact finite pattern bounds")


def nodes(n=12):
    """Gauss-Legendre nodes and weights obtained from the Legendre recurrence."""
    def evaluate(x):
        u, v = 1.0, x
        for j in range(2, n+1):
            u, v = v, ((2*j-1)*x*v-(j-1)*u)/j
        return v, n*(u-x*v)/(1.0-x*x)

    result = []
    for k in range(1, n+1):
        x = cos(pi*(k-0.25)/(n+0.5))
        for _ in range(15):
            y, dy = evaluate(x)
            x -= y/dy
        y, dy = evaluate(x)
        check(abs(y) < 1e-12, ("Legendre root", n, x, y))
        result.append((x, 2.0/((1.0-x*x)*dy*dy)))
    for j in range(2*n):
        exact = 0.0 if j % 2 else 2.0/(j+1)
        check(abs(fsum(w*x**j for x, w in result)-exact) < 1e-13,
              ("quadrature monomial", j))
    return result


def panel_rule(lo, hi, rule):
    num = ceil(abs(hi-lo))
    width = (hi-lo)/num
    for i in range(num):
        mid = lo+(i+0.5)*width
        for u, w in rule:
            yield mid+width*u/2, width*w/2


def integral(a, L, c, rule):
    """Compute v(c), c m(c) and c^2 e(c) on the two smooth half-intervals."""
    # x=ct. Truncation outside 130/a is only for numerical exploration.
    data = []
    for lo, hi, side in ((-min(c*L/2, 130/a), 0.0, -1),
                         (0.0, min(c*L, 130/a), 1)):
        for x, weight in panel_rule(lo, hi, rule):
            lr = log1p(x/(c*L))
            rma = exp(-a*lr)
            ch = c*(lr-L*expm1(-a*lr))
            data.append((weight*L/(L+lr), side, ch, rma))

    def evaluate(v):
        terms = []
        for weight, side, ch, rma in data:
            u = side*(v*rma-ch)
            p = exp(u)
            diff = side*p/(1+p)
            terms.append((weight*log1p(p), weight*rma*diff,
                          weight*rma*rma*p/(1+p)**2, weight*ch*diff))
        return [fsum(z) for z in zip(*terms)]

    v = 0.0
    for _ in range(8):
        obj, grad, hess, energy = evaluate(v)
        check(hess > 0, ("convexity", a, L, c))
        if abs(grad) < 5e-15:
            break
        v -= grad/hess
    obj, grad, hess, energy = evaluate(v)
    check(abs(grad) < 3e-13 and obj > 0 and energy > 0, (a, L, c, v, grad))
    return v, obj, energy


def diagnostic():
    rule = nodes()
    count = 0
    print("Numerical quadrature of c m(c) and c^2 e(c)")
    print("a     c     L       v(c)          c m(c)          c^2 e(c)")
    for a in (0.75, 1.0, 1.5, 2.5):
        C = pi*pi/(6*a)
        R = pi**4*(14*a*a+21*a+2)/(360*a**3)
        for c in (1.0, 2.0, 4.0, 16.0):
            estimates = []
            for L in (128, 256, 512, 1024):
                v, obj, energy = integral(a, L, c, rule)
                d = C*(1-1/(a*L)+1/(a*a*L*L))
                estimates.append((c*c*L*L*(obj-d),
                                  c*c*L*L*(energy-d)/3))
                check(all(isfinite(k) for k in (v, obj, energy)),
                      ("nonfinite", a, L, c))
                if c in (1.0, 2.0) and L == 512:
                    print(f"{a:4.2f} {c:3.0f} {L:5d}  {v: .10f}  "
                          f"{obj:.11f}  {energy:.11f}")
                count += 1
            # Extrapolate in 1/L using all four sample points.
            for values in zip(*estimates):
                row = list(values)
                for j in range(1, len(values)):
                    row = [(2**j*q-p)/(2**j-1) for p, q in zip(row, row[1:])]
                discrepancy = abs(row[0]/R-1)
                check(discrepancy < 1e-5, ("coefficient", a, c, row[0], R))
    print(f"{count} finite integrals, extrapolated fourth-term checks passed")
    print("The numerical comparisons do not prove the asymptotic estimates.")


if __name__ == "__main__":
    prime_patterns()
    diagnostic()
