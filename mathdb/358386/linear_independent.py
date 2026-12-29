"""Independent census by finite prefix projections and full convolutions.

This script is intentionally slower than fixed_linear.py. It does not import
the recurrence or any other local module. The traces are sorted by tuple.
"""
from concurrent.futures import ProcessPoolExecutor
from operator import add
from hashlib import sha256
from sys import argv


def check(ok):
    if not ok:
        raise ArithmeticError("independent coefficient check failed")

P4 = (1,0,1)
P9 = (1,0,0,1,0,0,1)
P25 = tuple(int(i % 5 == 0) for i in range(21))
P30 = (1,1,0,-1,-1,-1,0,1,1)


def append(p, g, cap=None):
    n = len(p)+len(g)-1
    if cap is not None:
        n = min(n, cap)
    q = [0]*n
    for j, x in enumerate(g[:n]):
        if x:
            for i, y in enumerate(p[:n-j]):
                q[i+j] += x*y
    return tuple(q)


def shift(p, h):
    return (0,)*h+p+(0,)*(20-h)


def col(abd):
    a,b,d = abd
    x = (1,)
    for g,e in ((P30,d), (P9,b), (P4,a)):
        for _ in range(e):
            x = append(x,g)
    cap = x[4]*x[4]//x[3]-x[5]
    hits = []
    maxdeg = len(x)-1+20*cap
    for c in range(cap+1):
        if c:
            # Independently compute all coefficients, including both halves.
            h0,h1,h2,h3,h4 = (shift(x,h) for h in (0,5,10,15,20))
            x = tuple(map(add, map(add,h0,h1), map(add,h2,map(add,h3,h4))))
        if x[len(x)//2] <= 0:
            continue
        strict = True
        m = len(x)//2
        for j in range(m,0,-1):
            u,v,w = x[j-1],x[j],x[j+1]
            if v < u or u <= 0:
                break
            left, right = v*v, u*w
            if left < right:
                break
            if strict and left == right:
                strict = False
        else:
            hits.append((a,b,c,d,len(x)-1,int(strict)))
    return cap+1,maxdeg,hits


def start(d):
    # Loop over a and b directly, using p_3 increasing by one at each b.
    cols = []
    p = (1,)
    for _ in range(d):
        p = append(p,P30,6)
    a = 0
    while p[2] <= d*d:
        z = p
        b = 0
        while z[3]*d <= z[2]**2:
            if 1 <= z[1] <= z[2] <= z[3] <= z[4] and z[3]**2 >= z[2]*z[4] and z[4]**2 >= z[3]*z[5]:
                cols.append((z[4]**2//z[3]-z[5],a,b,d))
            b += 1
            z = append(z,P9,6)
        a += 1
        p = append(p,P4,6)
    return [entry[1:] for entry in sorted(cols, reverse=True)]


if __name__=="__main__":
    jobs = int(argv[1])
    for d in map(int,argv[2:]):
        check(1 <= d and jobs >= 1)
        cols = start(d)
        with ProcessPoolExecutor(max_workers=jobs) as pool:
            result = list(pool.map(col,cols))
        hits = sorted(row for _,_,found in result for row in found)
        print(d, sum(n for n,_,_ in result), max((m for _,m,_ in result),default=0),
              len(hits), sum(x[-1] for x in hits), max((x[-2] for x in hits),default=0),
              sha256(repr(hits).encode()).hexdigest(), flush=True)
