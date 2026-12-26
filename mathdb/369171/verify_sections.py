"""Exact small Schur tests and numerical illustrations for the square-root law.

Integer Schur steps and coefficient comparisons use no floating point. The
reported scaled roots and norm deficits are double-precision illustrations
only. They are not used by any proof.
"""
from cmath import exp, pi, sqrt
from fractions import Fraction as F
from math import gcd, lcm


def exact_coeffs(q, n, a):
    c, d = [F(1)], [F(1)]
    for i in range(1, n+1):
        c.append(c[-1]*(i-1+a)/i)
        if i <= n//q:
            d.append(d[-1]*(i-1-a)/i)
    p = [sum(c[k-i*q]*d[i] for i in range(k//q+1)) for k in range(n+1)]
    # Logarithmic derivative (1+...+z^(q-1)) f' = a (1+...+z^(q-1))' f.
    for k in range(1, n+1):
        assert k*p[k] == sum(((a+1)*j-k)*p[k-j] for j in range(1,min(q-1,k)+1))
    if a == F(1,2):
        for k in range(n+1):
            assert sum(p[i]*p[k-i] for i in range(k+1)) == int(k < q)
    return p


def schur(p):
    denominator = lcm(*(x.denominator for x in p))
    c = [int(x*denominator) for x in p]
    while len(c) > 1:
        if abs(c[0]) <= abs(c[-1]):
            return False
        d = [c[0]*t-c[-1]*s for t,s in zip(c, reversed(c))][:-1]
        content = gcd(*d)
        c = [x//content for x in d]
    return bool(c[0])


def exact():
    count = 0
    for a in [F(1,4), F(1,2), F(3,5), F(16,25), F(641,1000)]:
        for q in range(1,13):
            p = exact_coeffs(q, 3*q, a)
            for n in range(3*q+1):
                assert schur(p[:n+1]), (a,q,n)
                count += 1
    print(count, 'exact sections passed.')
    # A real zero in (-1,0) for a rational exponent above the threshold.
    for q in range(2, 302, 2):
        p = exact_coeffs(q, q, F(3,4))
        if sum((-1)**k*x for k,x in enumerate(p)) < 0:
            assert not schur(p)
            print('Sign obstruction for a=3/4 and n=q=',q)
            return
    raise AssertionError('No obstruction in range')


def square_coeffs(q,n):
    # Coefficients from the two binomial series.
    c = [1.0]
    for k in range(1,n+1):
        c.append(c[-1]*(1-.5/k))
    d = [1.0] + [-c[k]/(2*k-1) for k in range(1,n//q+1)]
    return [sum(d[j]*c[k-j*q] for j in range(k//q+1)) for k in range(n+1)]


def roots(q):
    return [exp(2j*pi*l/q) for l in range(1,q)]


def second(q,r,zeta):
    s = sqrt(1-zeta)
    E = (sum(t**(-r)/(sqrt(1-t)*(sqrt(1-t)+s)) for t in roots(q))-1/(1-zeta))/q
    return r/q-0.25+zeta**(r+1)*E


def scaled_root(coefs, zeta):
    n = len(coefs)-1
    w = 0.854032656598197
    for _ in range(10):
        z = zeta*exp(w/n)
        f,g = coefs[-1],0
        for k in range(n-1,-1,-1):
            f,g = z*f+coefs[k], z*g+f
        step = n*f/(z*g)
        w -= step
        if abs(step) < 2e-13:
            break
    if abs(step) > 1e-8 or abs(f) > 1e-8:
        raise ArithmeticError('Newton iteration did not converge')
    return w


def limit_norm(q):
    # Integrate sin(qt)/sin(t) on each constant-sign subinterval.
    def primitive(t):
        from math import sin
        return (q%2)*t+2*sum(sin(k*t)/k for k in range(q-1,0,-2))
    return sum(abs(primitive((k+1)*pi/q)-primitive(k*pi/q)) for k in range(q))/pi


def illustrations():
    w0 = .854032656598197
    print('q r M   n log(radius) at sampled minimum   M^2 max error in w   norm deficit / main term')
    for q,r in [(2,0),(2,1),(3,2),(7,3),(16,0),(30,29)]:
        zetas = roots(q)
        for M in (16,32,64,128):
            n = q*M+r
            p = square_coeffs(q,n)
            ws = [scaled_root(p,z) for z in zetas]
            errors = [abs(w-w0*(1+second(q,r,z)/M)) for z,w in zip(zetas,ws)]
            target = sum(1/abs(1-z) for z in zetas)/(8*pi*q*M*M)
            ratio = (limit_norm(q)-sum(x*x for x in p))/target
            print(q,r,M, '   %.10f   %.7f    %.7f' % (min(w.real for w in ws),M*M*max(errors),ratio))


if __name__ == '__main__':
    exact()
    illustrations()
