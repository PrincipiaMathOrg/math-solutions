"""Small polynomial operations and D=z*d/dz for x=(5+4z)^(-1/2)."""
from math import comb
def trim(p):
    a=list(p)
    while a and not a[-1]:a.pop()
    return tuple(a)

def add(*args):
    return trim(sum(p[i] for p in args if i<len(p)) for i in range(max(map(len,args))))

def scale(p,t):
    return trim(a*t for a in p)

def mul(*args):
    out=(1,)
    for p in args:
        a=[0]*(len(p)+len(out))
        for i,b in enumerate(p):
            for j,c in enumerate(out):
                a[i+j]+=b*c
        out=trim(a)
    return out

def derivative(p):
    return trim(i*p[i] for i in range(1,len(p)))

def value(p,x):
    s=0
    for c in reversed(p):
        s=s*x+c
    return s

def divide(p,q):
    a=list(p)
    b=[0]*(len(p)-len(q)+1)
    while a and len(a)>=len(q):
        n=len(a)-len(q)
        t,v=divmod(a[-1],q[-1])
        assert v==0
        b[n]=t
        for j,c in enumerate(q):a[n+j]-=t*c
        while a and a[-1]==0:a.pop()
    assert not a
    return trim(b)

Y=(1,0,-5)
X=(0,1)
L=(1,3,-5,-7)
H=(1,4,-1)
Na=(3,6,-5)
Nu=(3,4,1)
polys=[(L,Na),(H,Nu)]  # lambda and the total amplitude (after canceling H)
for f,d in [((1,1),2), ((1,-1),2), ((1,0,-1),3)]:
    p = mul(H,f)
    polys.append((p,add(scale(p,d),scale(mul(X,derivative(p)),-1))))

def gen(pair,order,minus=0):
    # (D-minus)^order applied to y*N/(2*L), denominator (2*L)^(order+1).
    L,N=pair
    P=mul(Y,N)
    for i in range(1,order+1):
        r=add(mul(derivative(P),L),scale(mul(P,derivative(L)),-i))
        P=add(scale(mul(X,Y,r),-1),scale(mul(P,L),-2*minus))
    return P

def table(pair):
    plain=[divide(gen(pair,i),mul(X,Y)) for i in (1,2,3)]
    diff=[divide(gen(pair,i,1),mul(Y,Y)) for i in (2,3)]
    return plain+diff
