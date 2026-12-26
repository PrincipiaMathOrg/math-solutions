"""Exact sign polynomials for the order-three, type-(5,5) problem."""
from math import comb, factorial, gcd
from functools import lru_cache
from fractions import Fraction as Q
def trim(a):
    a=list(a)
    while a and a[-1]==0:a.pop()
    return tuple(a)
def add(*aa):
    return trim(sum(x[i] for x in aa if i<len(x)) for i in range(max(map(len,aa))))
def sc(a,u):
    return trim(x*u for x in a)
def sub(a,b):
    return add(a,sc(b,-1))
def mul(a,b):
    c=[0]*(len(a)+len(b))
    for i,u in enumerate(a):
        for j,v in enumerate(b):c[i+j]+=u*v
    return trim(c)
def der(a):
    return trim(i*x for i,x in enumerate(a) if i>0)
def ev(a,t):
    v=0
    for c in a[::-1]:v=v*t+c
    return v
def div(a,b):
    # exact polynomial division
    assert b
    a=list(a);c=[0]*(len(a)-len(b)+1)
    while a and len(a)>=len(b):
        f=Q(a[-1],b[-1]);i=len(a)-len(b)
        if f.denominator==1:f=f.numerator
        c[i]=f
        for j,v in enumerate(b):a[i+j]-=f*v
        while a and a[-1]==0:a.pop()
    return trim(c),trim(a)
def quo(a,b):
    q,r=div(a,b)
    assert not r
    return q
def powp(a,j):
    r=(1,)
    for _ in range(j):r=mul(r,a)
    return r
def row(n,i):
    # Infinity gives 4! times the high coefficient in the scaled tail.
    top=5 if n<0 else min(n,5)
    a=[0]*(top+1)
    for l in range(min(i,top)+1):
        a[top-l]=(-1)**(i-l)*comb(i,l)*(1 if n<0 else comb(n-l+4,4))
    return trim(a)
@lru_cache(None)
def data(n):
    """Return A_n, B_n and the four coefficients of C_n in powers of R."""
    cs=[]
    for j in range(4):
        terms=[]
        for i in range(j,4):
            u=i-j
            p=mul((0,)*u+(1,),powp((1,-1),5-u))
            terms.append(sc(mul(p,row(n,i)),6//factorial(j)*(-1)**u*comb(5,u)))
        cs.append(add(*terms))
    return row(n,4),row(n,5),cs
@lru_cache(None)
def minor(i,j):
    a,b,_=data(i)
    c,d,_=data(j)
    return sub(mul(a,d),mul(b,c))
def reduced(aa):
    if not any(aa):return aa
    # Remove common factors positive on (0,1).
    while all(not a or a[0]==0 for a in aa):
        aa=[a[1:] for a in aa]
    while all(ev(a,1)==0 for a in aa):
        aa=[quo(a,(1,-1)) for a in aa]
    g=gcd(*(item for a in aa for item in a))
    return tuple(trim(x//g for x in a) for a in aa)
@lru_cache(None)
def triple(i,j,k):
    """Build the raw identity before any separate positive sign reductions."""
    co=(minor(j,k),minor(k,i),minor(i,j))
    aa=[add(*(mul(c,data(v)[-1][l]) for v,c in zip((i,j,k),co))) for l in range(4)]
    return tuple(reduced([p])[0] if p else () for p in co),reduced(aa)
