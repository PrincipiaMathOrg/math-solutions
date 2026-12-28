"""Integer bounds for variations in one prime coordinate in PrimeBias.

No random sampling. All intervals are outward rounded at scale S.
"""
from math import gcd, isqrt
from argparse import ArgumentParser


S = 10**15


def ceildiv(x, y):
    return -(-x//y)


def check(ok, why):
    if not ok:
        raise ArithmeticError(why)


def weight(p, v):
    if v == 0:
        return S, S
    x = isqrt(S*S//p)
    lo = S*S//(S+x+1)
    hi = ceildiv(S*S, S+x)
    for _ in range(v-1):
        lo = lo*x//S
        hi = ceildiv(hi*(x+1), S)
    return lo, hi


def other_weights(q, n):
    lo, hi = [S]*(n+1), [S]*(n+1)
    prime = bytearray(b'\1')*(n+1)
    vals = [0]*(n+1)
    for p in range(3, n+1, 2):
        if not prime[p]:
            continue
        for c in range(p, n+1, 2*p):
            prime[c] = 0
            v, t = 1, c//p
            while t % p == 0:
                v += 1
                t //= p
            if p == q:
                vals[c] = v
            else:
                a, b = weight(p, v)
                lo[c] = lo[c]*a//S
                hi[c] = ceildiv(hi[c]*b, S)
    return lo, hi, vals


def bounds(q, limit, depth):
    # A finite lower estimate at every nonzero shift modulo q.
    root = isqrt(limit)
    check(root*root == limit and depth >= 1, (q, limit, depth))
    lo, hi, vals = other_weights(q, 2*limit)
    w = [weight(q, j) for j in range(max(depth, max(vals), 16)+1)]
    delta = [0]+[w[j-1][0]-w[j][1] for j in range(1, depth+1)]
    check(min(delta) == 0, delta)
    mod = q**depth
    bins = [0]*mod
    centre = 0
    for b in range(1, limit+1):
        if b % q == 0:
            continue
        bw = isqrt(S*S//b**5)
        inv = pow(2*b, -1, mod)
        for c in range(1, 2*b, 2):
            if gcd(b, c) != 1:
                continue
            j = vals[c]
            if j:
                centre += 2*(bw+1)*hi[c]*(S-w[j][0])
            else:
                idx = c*inv % mod
                bins[idx] += bw*lo[c]
                bins[-idx] += bw*lo[c]
    lower = [0]*mod
    for j in range(1, depth+1):
        m = q**j
        part = [0]*m
        for k, v in enumerate(bins):
            part[k % m] += v
        for k in range(mod):
            lower[k] += delta[j]*part[k % m]
    # The central tail has <= 2b/q^j + 1 odd numerators for each power.
    upper_avg = sum(ceildiv(w[j-1][1]-w[j][0], q**j) for j in range(1, 17))
    upper_avg += ceildiv(S, q**16)
    tail = ceildiv(4*S*S*upper_avg, root)+ceildiv(2*S**3, 3*root**3)
    return centre+tail, min(x for k, x in enumerate(lower) if k % q), tail


def diagnostic(q, limit, depth):
    h, l, t = bounds(q, limit, depth)
    print(q, limit, depth, 'centre at most', ceildiv(h*10**9, S**3),
          'new at least', l*10**9//S**3, 'tail at most', ceildiv(t*10**9, S**3),
          'gap', (l-h)*10**9//S**3, 'in 10^-9 units', flush=True)
    return l>h


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.parse_args()
    for q, limit, depth in [(3, 1024, 1), (5, 1024, 2), (7, 1024, 1)]:
        check(diagnostic(q, limit, depth), (q, limit, depth))
    print("PASS all unit shifts for q=3,5,7")
