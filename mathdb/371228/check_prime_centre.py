"""Enclose the value at the centre, independently of the maximum search.

Integer interval arithmetic at scale S. No library dependencies.
"""
from math import isqrt
from argparse import ArgumentParser

S = 10**22
ONE = S, S


def check(condition, data):
    if not condition:
        raise ArithmeticError(data)


def ceildiv(a, b):
    return -(-a//b)


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def neg(x):
    return -x[1], -x[0]


def scale(x, a, b=1):
    check(a >= 0 and b > 0, (a,b))
    return x[0]*a//b, ceildiv(x[1]*a, b)


def mul(x, y):
    v = (x[0]*y[0], x[0]*y[1], x[1]*y[0], x[1]*y[1])
    return min(v)//S, ceildiv(max(v), S)


def div(x, y):
    check(x[0] >= 0 and y[0] > 0, (x,y))
    return x[0]*S//y[1], ceildiv(x[1]*S, y[0])


def inv(n, h):
    """An interval for n^(-h/2)."""
    a = isqrt(S*S//(n**h))
    return a, a+1


def odd_zeta(n, h):
    # h=3,4; n even. The missing odd terms start at n+1.
    total = sum(inv(k,h)[0] for k in range(1,n,2))
    return (total+inv(n+1,h-2)[0]//(h-2),
            total+n//2+ceildiv(inv(n,h-2)[1], h-2))


def tables(n):
    prime = bytearray(b'\1')*(n+1)
    mu = [1]*(n+1)
    w = [ONE]*(n+1)
    ratio = ONE
    for p in range(3, n+1, 2):
        if not prime[p]:
            continue
        x = inv(p,1)
        local = div(ONE, add(ONE, x))
        # A_p = 1 + p^(-1/2) / ((p+1)(1+p^(-1/2))).
        ap = add(ONE, scale(mul(x,local),1,p+1))
        rp = scale(mul(ap,add(ONE,neg(inv(p,3)))),p*p,p*p-1)
        ratio = mul(ratio, rp)
        for c in range(p,n+1,2*p):
            prime[c] = 0
            t = c//p
            mu[c] *= -1
            u = local
            while t % p == 0:
                t //= p
                mu[c] = 0
                u = mul(u,x)
            w[c] = mul(w[c],u)
    # Euler ratios for p>n lie between 1-2 p^-3 and 1.
    ratio = mul(ratio, (S-ceildiv(S,n*n), S))
    a = mul(div(odd_zeta(n,3), odd_zeta(n,4)), ratio)
    return mu, w, a


def errors(n):
    # Compute the sums above m/2 for all odd m<=n by one reverse pass.
    e = [None]*(n+1)
    z = (2*inv(n+1,3)[0]//3, ceildiv(2*inv(n,3)[1],3))
    for b in range(n,0,-1):
        z = add(z,inv(b,5))
        m = 2*b-1
        if m <= n:
            # (2/3) (m/2)^(-3/2)
            x = isqrt((8*S*S)//(m**3))
            e[m] = add(z, neg(scale((x,x+1), 2, 3)))
            check(e[m][0] <= 0, (m, e[m]))
    return e


def centre(n):
    check(n >= 4 and n % 2 == 0, n)
    mu, w, a = tables(n)
    e = errors(n)
    # 2^(7/2)/3 times the main Euler product.
    v = isqrt(128*S*S)
    main = mul(scale((v,v+1),1,3), a)
    delta = (0,0)
    for d in range(1,n+1,2):
        if mu[d] == 0:
            continue
        step = inv(d,5)
        for m in range(1,n//d+1,2):
            term = mul(mul(w[m*d],step), e[m])
            delta = add(delta,term if mu[d] == 1 else neg(term))
    cutoff = add(main,scale(delta,2))
    tail = (ceildiv(2063*inv(n,3)[1],1000) if n >= 2**14
            else 6*inv(n,3)[1])
    return a, add(cutoff,(-tail,tail))


def show(name, interval):
    lo, hi = interval
    check(lo <= hi, (name,interval))
    print(name, 'in [', lo, ',', hi, '] /',S, flush=True)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--full',action='store_true')
    args=parser.parse_args()
    a,v=centre(2**(18 if args.full else 14))
    show('Euler constant', a)
    show('Value at -1', v)
    if args.full:
        check(1350863359*S < a[0]*10**9 and a[1]*10**9 < 1350863363*S,
              ('Euler product', a))
        check(404127595*S < v[0]*10**8 and v[1]*10**8 < 404127600*S,
              ('centre', v))
        print('PASS 4.04127595 < A(-1) < 4.04127600')
