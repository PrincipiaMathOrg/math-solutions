"""Arithmetic checks for the prime-sample law in PrimeBias.

The scalar support bounds use integers and outward rounding. They do
not test cancellation of Liouville correlations. Standard library only.
"""
from argparse import ArgumentParser
from collections import defaultdict
from math import gcd, isqrt, prod

S = 10**15


def check(ok, data):
    if not ok:
        raise ArithmeticError(data)


def ceil_div(x, y):
    return -(-x//y)


def lower_power(b):
    return isqrt(S*S//(b**5))


def mu_sieve(limit):
    mu = [1]*(limit+1)
    prime = [True]*(limit+1)
    for p in range(2, limit+1):
        if not prime[p]:
            continue
        for j in range(p, limit+1, p):
            mu[j] *= -1
            prime[j] = False
        for j in range(p*p, limit+1, p*p):
            mu[j] = 0
    return mu


def signed_groups(limit, modulus):
    """Collect the coefficients after odd-divisor Mobius inversion."""
    mu = mu_sieve(limit)
    groups = defaultdict(lambda: defaultdict(int))
    weights = [0]+[lower_power(b)+1 for b in range(1, limit+1)]
    for d in range(1, limit+1, 2):
        if mu[d]:
            row = groups[gcd(d, modulus)]
            for j in range(1, limit//d+1):
                row[j] += mu[d]*weights[d*j]
    return groups


def local_weight(p, v, upper):
    if not v:
        return S
    x = isqrt(S*S//p)
    if upper:
        a = ceil_div(S*S, S+x)
        for _ in range(1, v):
            a = ceil_div(a*(x+1), S)
    else:
        a = S*S//(S+x+1)
        for _ in range(1, v):
            a = a*x//S
    return a


def capped(r, caps):
    ans = S
    for p, h in caps:
        v = 0
        while v < h and r % p == 0:
            v += 1
            r //= p
        ans = ceil_div(ans*local_weight(p, v, True), S)
    return ans


def upper_array(limit, caps):
    modulus = prod(p**h for p, h in caps)
    results = [0]*modulus
    base = 0
    for tag, coeff in signed_groups(limit, modulus).items():
        q = modulus//tag
        block = [capped(tag*(2*i+1), caps) for i in range(q)]
        prefix = [0]
        for term in block+block:
            prefix.append(prefix[-1]+term)
        by_class = [0]*q
        for j, weight in coeff.items():
            cycles, left = divmod(2*j, q)
            base += cycles*prefix[q]*weight
            if left == 0:
                continue
            for k in range(q):
                start = (j*k) % q
                by_class[k] += weight*(prefix[start+left]-prefix[start])
        for k in range(modulus):
            results[k] += by_class[k % q]
    return [base+x for x in results]


def lower_centre(limit):
    """The signed Mobius sum exactly reproduces rounded primitive weights."""
    weights = [0]+[lower_power(b) for b in range(1, limit+1)]
    mu = mu_sieve(2*limit)
    W = [S]*(2*limit+1)
    prime = bytearray(b'\1')*(2*limit+1)
    for p in range(3, 2*limit+1, 2):
        if not prime[p]:
            continue
        for j in range(p, 2*limit+1, 2*p):
            prime[j] = 0
            v, n = 1, j//p
            while n % p == 0:
                v += 1
                n //= p
            W[j] = W[j]*local_weight(p, v, False)//S
    total = 0
    for d in range(1, limit+1, 2):
        if not mu[d]:
            continue
        a = 0
        for j in range(1, limit//d+1):
            a += W[(2*j-1)*d]
            total += mu[d]*weights[d*j]*2*a
    return total


# Upper bound for the tail using only small prime factors.
CAPS = ((3, 2), (5, 1), (7, 1), (11, 1))
REFINE = (13, 5, 3, 17, 7, 19, 23, 29, 31, 11)


def upper_tail(limit, end):
    """Integer bound in units S^(-2). The final endpoint is a square."""
    check(isqrt(end)**2 == end and limit < end, (limit, end))
    phi = list(range(end+1))
    count = [1]*(end+1)
    for p in range(3, end+1, 2):
        if phi[p] == p:
            for j in range(p, end+1, p):
                phi[j] -= phi[j]//p
                count[j] *= 2
    mean = {}
    for p, h in CAPS:
        den = p**h
        value = local_weight(p, h, True)
        for u in range(h):
            value += (p-1)*p**(h-1-u)*local_weight(p, u, True)
        mean[p] = ceil_div(value, den)
    tab = {}
    for mask in range(1 << len(CAPS)):
        val = S
        for i, (p, h) in enumerate(CAPS):
            if mask & (1 << i):
                val = ceil_div(val*mean[p], S)
        tab[mask] = val
    result = ceil_div(4*S*S, isqrt(end))
    for b in range(limit+1, end+1):
        mask = sum(1 << i for i, (p, h) in enumerate(CAPS) if b % p)
        total = 2*phi[b]*tab[mask]+3*count[b]*S
        result += (lower_power(b)+1)*total
    return result


def test_direct():
    """Check the integer inversion separately, before using the larger caps."""
    caps = ((3, 2), (5, 1), (7, 1))
    limit = 19
    scores = upper_array(limit, caps)
    for k, expected in enumerate(scores):
        direct = 0
        for b in range(1, limit+1):
            for a in range(1, 4*b, 2):
                if gcd(a, b) == 1:
                    direct += (lower_power(b)+1)*capped(2*b*k+a, caps)
        check(expected == direct, (k, expected, direct))
    print('PASS', len(scores), 'direct comparisons of the rounded upper bound')


def refinements(rows, modulus):
    """Root tables. Each form hits one child, or none for a higher power."""
    steps = []
    for p in REFINE:
        q, v = modulus, 0
        while q % p == 0:
            q //= p
            v += 1
        # The factor on a hit is 1/(1+1/sqrt(p)) or 1/sqrt(p).
        ratio = local_weight(p, 1, True) if v == 0 else isqrt(S*S//p)+1
        power = p**(v+1)
        roots = defaultdict(list)
        for i, (slope, offset, _) in enumerate(rows):
            if slope % p:
                root = (-offset*pow(slope, -1, power)) % power
                roots[root].append(i)
        steps.append((p, power, ratio, roots, modulus))
        modulus *= p
    return steps


def verify_upper():
    limit = 4096
    target = 41*S*S//10
    tail = upper_tail(limit, 262144)
    base = upper_array(limit, CAPS)
    modulus = len(base)
    check(modulus == 3465, modulus)
    rows = [(2*b, a, lower_power(b)+1) for b in range(1, 81)
            for a in range(1, 4*b, 2) if gcd(a, b) == 1]
    steps = refinements(rows, modulus)
    visits = [0]*(len(steps)+1)
    peak = 0

    def visit(k, score, values, level):
        nonlocal peak
        if score < target:
            peak = max(peak, score)
            return
        visits[level] += 1
        check(level < len(steps), ('unresolved class', k, score))
        p, power, ratio, roots, step = steps[level]
        for u in range(p):
            child = k+step*u
            bound = score
            modified = []
            for i in roots.get(child % power, ()):
                previous = values[i]
                modified.append((i, previous))
                values[i] = ceil_div(previous*ratio, S)
                bound -= previous-values[i]
            visit(child, bound, values, level+1)
            for i, previous in modified:
                values[i] = previous

    for k, value in enumerate(base):
        if value+tail < target:
            peak = max(peak, value+tail)
            continue
        values = [c*capped(m*k+a, CAPS) for m, a, c in rows]
        visit(k, value+tail, values, 0)
    check(0 < peak < target, 'upper endpoint')
    print('Prefix maximum <', ceil_div(max(base)*10**7, S*S)+1, '/ 10^7')
    print('Tail bound <', ceil_div(tail*10**7, S*S)+1, '/ 10^7')
    print('Active nodes by level:', visits)
    print('Largest terminal bound <', ceil_div(peak*10**7, S*S)+1, '/ 10^7')
    print('PASS M < 4.10')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--full', action='store_true')
    opts = parser.parse_args()
    test_direct()
    centre = lower_centre(262144)
    check(centre > 40369*S*S//10000, 'lower endpoint')
    print('PASS M >', centre*10**7//(S*S), '/ 10^7 at the centre after truncation')
    if opts.full:
        verify_upper()
    else:
        print('Use --full to certify the upper endpoint.')
