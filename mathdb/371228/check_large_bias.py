"""Exact local, primitive-ratio and finite overshoot checks for RunBias.

Python >=3.10, standard library only. No execution of floating point tests.
"""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as F
from math import gcd, isqrt, prod

ZERO = (F(0), F(0))
ONE = (F(1), F(0))


def require(ok, info):
    if not ok:
        raise ArithmeticError(info)


# Pairs represent a+b/sqrt(p).
def half_power(p, i):
    """Return p^(i/2) in the pair basis, also for negative odd i."""
    if i % 2:
        return F(0), F(p)**((i+1)//2)
    return F(p)**(i//2), F(0)


def add(u, v):
    return u[0]+v[0], u[1]+v[1]


def scale(u, a):
    return u[0]*a, u[1]*a


def mul(p, u, v):
    return u[0]*v[0]+u[1]*v[1]/p, u[0]*v[1]+u[1]*v[0]


def div(p, u, v):
    return scale(mul(p, u, (v[0], -v[1])), 1/(v[0]**2-v[1]**2/p))


def local_rows(p, e, maximum=12):
    """Collect the unnormalised rows directly from the exclusion rule."""
    y = F(1, p**e)
    x = half_power(p, -3)
    raw = defaultdict(lambda: ZERO)
    raw[0] = ONE
    for level in range(1, 2*maximum+2):
        w = scale(half_power(p, -3*level), 1/(1-y))
        pos = level//2
        neg = level-(max(level-e, 0)+1)//2
        raw[pos] = add(raw[pos], w)
        raw[neg] = add(raw[neg], scale(w, -y))
    require(raw[0] == add(ONE, scale(x, 1/(1-y))), (p, e, 'constant'))
    for j in range(1, maximum+1):
        if j < e:
            num = add(add(ONE, x), scale(half_power(p, 3*j-2*e), -1))
        else:
            num = mul(p, add(ONE, x), add(ONE, scale(half_power(p, e), -1)))
        expected = scale(num, F(1, p**(3*j))/(1-y))
        require(raw[j] == expected, (p, e, j, 'raw', raw[j], expected))

    # The raw tail is geometric from e on. Normalisation at exponent zero
    # cancels in the quotient of a local tail by the full series.
    tail = {maximum: scale(raw[maximum], 1/(1-F(1, p**3)))}
    for j in range(maximum-1, -1, -1):
        tail[j] = add(raw[j], tail[j+1])
    for j in range(maximum+1):
        v = mul(p, half_power(p, 5*j), div(p, tail[j], tail[0]))
        if j <= e:
            first = scale(add(half_power(p, -j), (-F(p)**(j-e), F(0))), 1/(1-y))
            require(v == first, (p, e, j, 'first V', v, first))
        if j >= e:
            second = scale(div(p, half_power(p, e-j), add(ONE, half_power(p, -e))), -1)
            require(v == second, (p, e, j, 'second V', v, second))
    return maximum, maximum+1


def check_grouping():
    steps = 0
    for k in range(1, 51):
        for r in range(1, 1000, 2):
            change = (-1)**(r//(2*k+2))-(-1)**(r//(2*k))
            windows = sum(2*(-1)**(j+1) for j in range(1, r//(2*k)+1)
                          if 2*k*j < r < 2*(k+1)*j)
            require(change == windows, (k, r, change, windows))
            steps += 1

    limit = 199
    weights = {r: F((-1)**(r//7), r**3) for r in range(1, limit+1, 2)}

    def f(t):
        return sum(w*(-1)**(r//(2*t)) for r, w in weights.items())

    for k in range(1, 31):
        direct = -f(k)+2*f(k+1)-f(k+2)
        grouped = F(0)
        for b in range(1, limit//(2*k)+1):
            for a in range(1, 4*b, 2):
                r = 2*b*k+a
                if gcd(a, b) != 1 or r > limit:
                    continue
                sign = (-1)**(b+1)*(1 if a < 2*b else -1)
                grouped += 2*sign*sum(weights[t*r] for t in range(1, limit//r+1, 2))
        require(direct == grouped, (k, direct, grouped))
    print('PASS', steps, 'step changes and 30 signed primitive-ratio identities')


def prove_prime(p):
    if p == 111_540_360_123_799_507:
        divisors = [2, 3, 3, 2_293_141, 2_702_270_237]
        require(prod(divisors) == p-1, 'order factorisation')
        require(pow(5, p-1, p) == 1, 'full power')
        for q in set(divisors):
            prove_prime(q)
            require(pow(5, (p-1)//q, p) != 1, (q, 'incomplete order'))
        return
    require(p >= 2 and all(p % i for i in range(2, isqrt(p)+1)), (p, 'prime'))


def check_intervals(k, cap):
    require(k > 2*cap, 'square spacing')
    count = 0
    top = 2*k+4
    for z in range(1, cap+1):
        high = top*z
        u = isqrt(high-1)
        # Equivalent to testing u^2-2*k*z in {z, 3*z}.
        diff = high-u*u
        if diff < 4*z:
            count += 1
            require(diff in (z, 3*z), (k, z, u, diff))
    require(count == isqrt(cap)+isqrt(cap//3), 'interval count')
    return count


def overshoot(full):
    examples = [
        (47, (1129, 20399, 847129), (4793, 2350089017), -1),
        (71, (1277, 111540360123799507), (283, 192553, 1509126298579), 1),
    ]
    require(173_205**2 < 3*100_000**2, 'lower bound for sqrt(3)')
    require(1+F(3, 4)+F(3, 4)**2/2 > 2, 'log(2) < 3/4')
    J, H = 2**13, 2**26
    cap = H if full else 2**15
    for index, fm, fn, sign in examples:
        m = n = 1
        for _ in range((index-1)//2):
            m, n = 2*m+3*n, m+2*n
        k = (m*m-1)//2
        require(m == prod(fm) and n == prod(fn), (index, 'factorisations'))
        require(2*k+1 == m*m and 2*k+3 == 3*n*n and n % 3, 'Pell equation')
        require(len(set(fm+fn)) == len(fm+fn), 'squarefreeness')
        for p in fm+fn:
            prove_prime(p)
            require(p >= 2*index-1, (p, 'prime index lower bound'))
        require((-1)**len(fm) == sign == -(-1)**len(fn), 'main signs')
        lower = (F(2*k, m*m)**3*prod(F(p, p+1) for p in fm)
                 + F(2*k, 3*n*n)**3*F(3*73205, 800000)*prod(F(p, p+1) for p in fn))
        require(lower > F(127276, 100000), (index, 'main term lower bound'))
        require(4*10**8 < isqrt(k//4), (index, 'distant tail'))
        require(F(127276, 100000)-F(2, J)-F(20, isqrt(H))-F(1, 10**8) > F(127, 100),
                (index, 'remainder arithmetic'))
        count = check_intervals(k, cap)
        print('PASS index', index, 'k =', k, 'tested', cap, 'intervals, hits', count)
        if full:
            require(count == 12921, (index, count))
            print('Complete series:', sign, '* R_k > 1.27')
        else:
            print('Prefix only. Use --full to certify the complete series.')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--full', action='store_true')
    args = parser.parse_args()
    rows = tails = 0
    for p in (3, 5, 7, 11, 13):
        for e in range(1, 11):
            r, t = local_rows(p, e)
            rows += r
            tails += t
    print('PASS', rows, 'nonconstant local rows and', tails, 'V factors, e = 1..10')
    check_grouping()
    overshoot(args.full)


if __name__ == '__main__':
    main()
