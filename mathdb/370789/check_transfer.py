"""Exact comparison of class sums and inverse power counts (Python 3.10+).

No external files or imports beyond the standard library. The optional
numerical examples are explicitly labeled. All integer checks remain
enabled under python -O. The convention at a multiple of q is essential.
"""
from math import fsum, isqrt


def require(value, label):
    if not value:
        raise ArithmeticError(label)


def root(n, degree):
    """Binary search with a bit-length upper bound."""
    if degree == 2:
        return isqrt(n)
    lo, hi = 0, 1 << ((n.bit_length()+degree-1)//degree)
    while hi > lo+1:
        mid = (lo+hi)//2
        if mid**degree <= n:
            lo = mid
        else:
            hi = mid
    require(lo**degree <= n < hi**degree, ("root", n, degree))
    return lo


def exact(n, m, d):
    """Check each q and each r. Capital M in the note is m here."""
    q0 = n**(d-1)
    terms = [root(q0*j, d) for j in range(1, m+1)]
    end = terms[-1]
    powers = [k**d for k in range(1, end+1)]
    cases = exact_hits = 0
    for q in range(1, m+1):
        # Residue numerators in (0, q*q0], including exact hits at q*q0.
        upper = [(v-1) % (q*q0)+1 for v in powers]
        exact_hits += sum(value == q*q0 for value in upper)
        # Independent row sums use Python slicing by q.
        total_q = sum(terms[q-1::q])
        delta_q = q-(m-q) % q
        for r in range(1, q+1):
            row = terms[r-1::q]
            delta = q-(m-r) % q
            require(delta-delta_q == q*(len(row)-m//q)+r-q,
                    ("endpoint", n, m, d, q, r))
            left = q*(sum(row)-total_q)-end*(delta-delta_q)
            right = q*sum(v <= r*q0 for v in upper)-r*end
            require(left == right, ("transfer", n, m, d, q, r, left, right))
            cases += 1
    if m == n and d == 2 and n % 2:
        require(sum(terms[::2])-sum(terms[1::2]) == (n+1)//2,
                ("square alternating", n))
    return cases, exact_hits


def zeta_minus(beta, a, k=128):
    """Floating-point Euler--Maclaurin value for illustration only."""
    y = k+a
    return fsum([*((j+a)**beta for j in range(k)),
                 -y**(1+beta)/(1+beta), y**beta/2,
                 -beta*y**(beta-1)/12,
                 beta*(beta-1)*(beta-2)*y**(beta-3)/720])


def classes(n, m, d, q):
    """Compare the centered list with the finite and infinite profiles."""
    b = 1/d
    s = n**(1-b)
    samples = [root(n**(d-1)*j, d) for j in range(1, m+1)]
    z = m/q
    first, second = 0.0, 0.0
    for r in range(1, q+1):
        a, delta = r/q, 1-((m-r) % q)/q
        row = samples[r-1::q]
        g = (sum(row) - s*m**(1+b)/(q*(1+b)) + len(row)/2
             - (delta-0.5)*s*m**b) / (s*q**b)
        limit = zeta_minus(b, a)
        # Use the finite sum itself, independently of a second zeta tail.
        shape = (fsum((j+a)**b for j in range(len(row)))
                 - z**(1+b)/(1+b) - (delta-0.5)*z**b)
        if q == m:
            require(abs(shape-(a**b-a+0.5-1/(1+b))) < 1e-10, ("shape", q, r))
        first = max(first, abs(g-limit))
        second = max(second, abs(g-shape))
    print(f"NUMERIC n={n} M={m} d={d} q={q} Z-error={first:.9f} "
          f"finite-error={second:.9f}")


def alternate(n, d):
    b = 1/d
    a = sum((-1)**(j+1)*root(n**(d-1)*j, d) for j in range(1, n+1))
    scaled = (a-(-1)**(n+1)*n/2)/n**(1-b)
    prediction = (1-2**(1+b))*zeta_minus(b, 1)
    print(f"NUMERIC n={n} d={d} alternating={a} centered={scaled:.9f} "
          f"limit={prediction:.9f}")


if __name__ == "__main__":
    total = hits = 0
    for n in range(1, 49):
        for d in range(2, 7):
            for m in sorted({max(1, n//3), n, n+3}):
                cases, exact_hits = exact(n, m, d)
                total += cases
                hits += exact_hits
    print("EXACT class identities", total, "upper-endpoint occurrences", hits)
    for q in (1, 2, 8, 32, 128, 512, 2048, 8192):
        classes(8192, 8192, 3, q)
    for d in (3, 4, 5):
        for n in (9999, 10000, 100001):
            alternate(n, d)
