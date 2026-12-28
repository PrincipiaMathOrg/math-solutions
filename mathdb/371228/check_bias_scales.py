"""Products and finite checks for ChangingScale. Python >= 3.10.

The squarefree enclosure uses only integers, with explicit remainders.
Other numerical comparisons are finite diagnostics, without a limiting
error estimate. Standard library only.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from math import ceil, floor, gcd, isclose, isqrt, prod, sqrt


def require(valid, info):
    if not valid:
        raise ArithmeticError(info)


def primes_up_to(limit):
    sieve = bytearray(b'\1')*(limit+1)
    sieve[:2] = b'\0\0'
    for p in range(2, isqrt(limit)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes(1+(limit-p*p)//p)
    return (i for i in range(2, limit+1) if sieve[i])


def squarefree_bounds(root):
    """Enclose H2, A2 and B2 using the coprime-to-210 tail bound."""
    limit = root*root
    scale = 10**18
    lo = hi = scale
    count = 0
    for p in primes_up_to(limit):
        if p == 2:
            continue
        t = isqrt(scale*scale//p)
        den = p*(p+1)*scale
        low = (p-1)*((p+2)*scale-t-1)
        high = (p-1)*((p+2)*scale-t)
        lo = lo*low//den
        hi = (hi*high+den-1)//den
        count += 1
    classes = sum(gcd(i, 210) == 1 for i in range(210))
    require(classes == 48 and limit > 7, 'tail classes')
    tail = classes*(F(1, root**3)+F(2, root**4)
                    +(F(2, root)+F(2, root**2))/210)
    h_lo = F(lo, 3*scale)*(1-tail)
    h_hi = F(hi, 3*scale)
    sq = isqrt(2*scale**2)
    a_lo = 4*(2-F(sq+1, scale))*h_lo
    a_hi = 4*(2-F(sq, scale))*h_hi
    print('Squared cutoff =', limit, 'odd primes =', count)
    for label, a, b in [('H2', h_lo, h_hi), ('A2', a_lo, a_hi),
                        ('B2', 4*h_lo, 4*h_hi)]:
        require(0 < a < b, (label, a, b))
        print(label, 'in [', floor(a*10**7), ',', ceil(b*10**7), '] / 10^7')
    return (h_lo, h_hi), (a_lo, a_hi), (4*h_lo, 4*h_hi)


def local(p, j, e):
    if j < e:
        return (p**(-j/2)-p**(j-e))/(1-p**(-e))
    return -p**(-(j-e)/2)/(1+p**(-e/2))


def local_tests():
    steps = 0
    for e in range(2, 11):
        alpha = 2-2/e
        w = 5-6/e
        for p in (3, 5, 7, 11, 13, 17, 97, 211):
            cartesian = 0.
            for j in range(e):
                for t in range(18):
                    value = p**(j/2)*local(p, j+e*t, e)
                    majorant = max(1., p**(3*j/2-e))
                    require(abs(value) <= majorant*(1+1e-12), (e, p, j, t))
                    cartesian += abs(value)**alpha/p**(j+t)
                    steps += 1
            flat = sum(abs(local(p, u, e))**alpha/p**(u/e)
                       for u in range(18*e))
            require(isclose(flat, cartesian, rel_tol=1e-12), (e, p, 'sum'))
            if e == 2:
                factor = (1-1/p)**2*(cartesian+1/(p**w-1))
                closed = (p-1)/(p+1)*(1+2/p-p**(-1.5))
                require(isclose(factor, closed, rel_tol=1e-12), (p, factor, closed))
                require(0 < 1-closed <= 2/p**2+p**(-1.5), (p, closed))
    print('PASS', steps, 'local majorants and 72 Euler factor identities')


def factorisations(n, prime_list):
    for p in prime_list:
        if p*p > n:
            break
        count = 0
        while n % p == 0:
            count += 1
            n //= p
        if count:
            yield p, count
    if n > 1:
        yield n, 1


def finite_rows():
    primes = list(primes_up_to(300))
    count = 0
    for e in (2, 3, 4, 5, 8):
        for r in range(1, 4000, 2):
            factors = list(factorisations(r, primes))
            d = prod(p**(u % e) for p, u in factors)
            m = prod(p**(u//e) for p, u in factors)
            lam = (-1)**sum(u//e for p, u in factors)
            psi = prod((-1)**(u//e)*p**((u % e)/2)*local(p, u, e)
                       for p, u in factors)
            direct = prod(local(p, u, e) for p, u in factors)
            require(d*m**e == r, (r, e, d, m))
            require(isclose(sqrt(r)*direct, m**(e/2)*lam*psi, rel_tol=1e-12),
                    (r, e, lam, psi))
            count += 1
    print('PASS', count, 'factorisations with the signed correction')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--full', action='store_true')
    args = parser.parse_args()
    local_tests()
    finite_rows()
    squarefree_bounds(2000 if args.full else 250)
