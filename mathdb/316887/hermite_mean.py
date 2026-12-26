"""Certified Hermite means from reciprocal Dirichlet moments.

Only Python's standard library is needed. All public inputs are rational.
Use Fraction, integers or strings rather than floating-point numbers.
"""
from fractions import Fraction as F
from math import ceil


def rational(x):
    if not isinstance(x, (F, int, str)):
        raise TypeError("supply a rational as a Fraction, integer or string")
    return F(x)


def lower_power(x, k, bits):
    """For 0 <= x <= 1, return x**k rounded down with error < 2k/2**bits."""
    if not (0 <= x <= 1 and k >= 1 and bits >= 1):
        raise ValueError('invalid power bounds')
    if x in (0, 1):
        return F(x)
    unit = 1 << bits
    base = (unit*x.numerator)//x.denominator
    value = base
    for digit in bin(k)[3:]:
        value = (value*value) >> bits
        if digit == '1':
            value = (value*base) >> bits
        if value == 0:
            break
    return F(value, unit)


def moments(alpha, beta, tau, q, degree):
    """Return paired truncated moments as a function of the common coordinate."""
    d = alpha+beta+1
    h = [F(1)]
    c = [F(1)]
    for j in range(1, degree+1):
        v = (alpha-beta)*tau*h[-1]
        if j >= 2:
            v += (alpha+beta+j-2)*tau*tau*h[-2]
        h.append(v/j)
        c.append(c[-1]*(q-j+1)/(d+j-1))

    def evaluate(t):
        xi = (2*t-1)*tau
        a = b = pa = pb = F(1)
        for j in range(1, degree+1):
            pa = h[j]+xi*pa
            pb = (-h[j] if j % 2 else h[j])+xi*pb
            a += c[j]*pa
            b += c[j]*pb
        return a, b
    return evaluate


def enclose(a, b, m1, m2, p, epsilon, *, stats=None):
    """Enclose Horwitz's mean in a rational interval of width <= epsilon.

    For an integer p in 0,...,m1+m2+1 this uses the logarithmic extension.
    With stats={} the dictionary receives the truncation and work counts.
    """
    if not isinstance(m1, int) or not isinstance(m2, int) or not m1 > m2 >= 0:
        raise ValueError('orders must be integers m1 > m2 >= 0')
    a, b, p, epsilon = map(rational, (a, b, p, epsilon))
    if not (0 < a < b and epsilon > 0):
        raise ValueError('require 0 < a < b and a positive tolerance')
    alpha, beta, k = m1+1, m2+1, m1-m2
    A, B = 1/a, 1/b
    tau = (A-B)/(A+B)
    q = -1-p
    C = max(1, ceil(abs(q)))
    low = (1-tau)**C
    high = 1/low
    tol = min(F(1), epsilon*B*B/(A-B))
    err = tol*low*low/(8*high)
    if q.denominator == 1 and q >= 0:
        degree = int(q)
    else:
        ratio = (1+tau)/2
        degree = 0
        tail = ratio/(1-tau/ratio)**C
        while tail > err/4:
            degree += 1
            tail *= ratio
    bits = max(1, ceil(8*k*high/err).bit_length())
    eval_moments = moments(alpha, beta, tau, q, degree)
    lo, hi = F(0), F(1)
    steps = 0
    ambiguous = False
    while hi-lo > tol:
        mid = (lo+hi)/2
        pa, pb = eval_moments(mid)
        if mid <= F(1, 2):
            value = pa - lower_power(mid/(1-mid), k, bits)*pb
        else:
            value = lower_power((1-mid)/mid, k, bits)*pa - pb
        steps += 1
        if value > err:
            lo = mid
        elif value < -err:
            hi = mid
        else:
            lo, hi = max(lo, mid-tol/4), min(hi, mid+tol/4)
            ambiguous = True
            break
    answer = (1/(B+(A-B)*hi), 1/(B+(A-B)*lo))
    assert a <= answer[0] <= answer[1] <= b and answer[1]-answer[0] <= epsilon
    if stats is not None:
        stats.update(degree=degree, bits=bits, bisections=steps,
                     small_residual=ambiguous)
    return answer


if __name__ == '__main__':
    for m1, m2, p in [(5, 3, '-1/2'), (10**6, 0, 0), (10**12, 10**12-1, '-2')]:
        stats = {}
        left, right = enclose(1, 2, m1, m2, p, '1e-10', stats=stats)
        print(m1, m2, p, left, right, stats)
