"""Finite tests for Three limit laws for Garcia's quadratic-residue jumps.

All identities through the counting and filtering tests use integers.
The last test of the complex local projection uses floating point.
Python 3.10+, standard library only.
"""
from cmath import exp
from math import pi, sqrt, isqrt, gcd


def check(ok, name):
    if not ok:
        raise ArithmeticError(name)


def chi(d):
    return (0, 1, 0, -1)[d % 4]


def step(j, q):
    s = 4*(j % q)
    return 1 if s < q or s > 3*q else -1


def psi(j, q):
    """The centered sawtooth at j/q, multiplied by 2q."""
    r = j % q
    return 2*r-q if r else 0


def v(q):
    return sum(step(j, q)*psi(j*j, q) for j in range(1, q//2+1))


def check_jumps(limit):
    for n in range(4, limit+1):
        q = 4*n-1
        jn = sum((j-1)**2 % q + (j+1-3*n) % q >= q for j in range(2, n+3))
        d = max(s for s in range(1, isqrt(q)+1) if q % (s*s) == 0)
        m = n//4
        b = sum(isqrt(k*q) for k in range(1, m+1))
        t = sum((1+isqrt(4*k*q+3*q-4))//2 for k in range(m))
        check(jn == 1+m+b-t-d//4, ("pair", n))
        check((8*jn-3*n)*q == 4*(1+(d % 4 == 3))*q-n+4*v(q), ("quarter", n))
    print(f"Direct jump, paired and signed formulas agree at n=4..{limit}")


def check_filter(limit):
    cases = 0
    for q in range(1, limit+1, 2):
        for g in range(1, q+1, 2):
            if q % g:
                continue
            b = q//g
            # g times the sum after projection, still scaled by 2q.
            direct = 0
            for j in range(q):
                filtered = sum(psi(j*j+b*t, q) for t in range(g))
                check(filtered == g*psi(j*j, b), ("sampling", j, q, g))
                direct += step(j, q)*filtered
            check(direct == 2*g*chi(g)*v(b), ("frequency filter", q, g))
            cases += 1
    print(cases, "exact divisor filters verified through odd modulus", limit)


def e(a, q):
    return exp(2j*pi*(a % q)/q)


def terms(h, q):
    acc = 0j
    for a in range(h+1):
        s = (2*a < h)-(2*a > h)
        acc += (.5 if a in (0, h) else 1)*s*e(-q*a*a, 4*h)
    return -(e(1, 8)*acc).imag/(pi*sqrt(2)*h**1.5)


def local_test(p, maximum):
    """Direct evaluation at all p possible residues, for one fixed background."""
    from math import lcm
    period = 4*lcm(*range(1, maximum+1))
    check(gcd(period, p) == 1, "CRT")
    z, t, g = [], [], []
    invtwo = pow(2, -1, p)
    for y in range(p):
        q = -1+period*((4*y+1)*pow(period, -1, p) % p)
        zi = sum(e(y*j*j-invtwo*j, p) for j in range(p))/sqrt(p)
        check(abs(abs(zi)-int(y != 0)) < 2e-12, ("Gaussian test", y, p))
        z.append(zi)
        t.append(terms(p, q))
        g.append(sum(terms(p*m, q) for m in range(1, maximum+1)))

    def covariance(values, weights):
        def avg(seq):
            return sum(x*w for x, w in zip(seq, weights))/sum(weights)
        return p*(avg([x*y for x, y in zip(values, z)])-avg(values)*avg(z))

    # The zero class has masses 1/p, 1/(p+1), and 0, respectively.
    weights = ([1]*p, [p-1]+[p]*(p-1), [0]+[1]*(p-1))
    for w in weights:
        main = covariance(t, w)
        combo = covariance(g, w)
        check(abs(main.real+1/(pi*pi)) < .003, ("main sign", p, main))
        check(combo.real < -.5/(pi*pi), ("combined test", p, combo))
        print(f"p={p}, mass(0)={w[0]/sum(w):.6f}, real projection "
              f"m=1: {main.real:.7f}, m<= {maximum}: {combo.real:.7f}")


if __name__ == "__main__":
    check_jumps(4000)
    check_filter(401)
    for prime in (103, 199):
        local_test(prime, 9)
