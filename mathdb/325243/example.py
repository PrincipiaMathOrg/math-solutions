"""Exact rational certificate for an order-three, type-(5,5) example."""
from fractions import Fraction as F
from math import comb, factorial

if not __debug__: raise SystemExit('Run without -O.')
q=F(11,25)
R=F(73,8)
d=1-q

def h_to_w(h):
    out=[F(0)]*6
    for j,a in enumerate(h):
        for i in range(j+1):out[i]+=a*comb(j,i)*(-1)**(j-i)
    return out

def base_h():
    out=[F(0)]*6
    for n in range(4):
        out[n]=sum(F(comb(5,j))*d**(5-j)*(-q)**j*R**(n-j)/factorial(n-j)
                   for j in range(n+1))
    return out

def gj(N,j):
    return sum(N[i]*F(comb(j-i+4,4))*q**(j-i) for i in range(min(j,5)+1))

h0=base_h();h4=[F(0)]*4+[F(1),F(0)];h5=[F(0)]*5+[F(1)]
N0,N4,N5=map(h_to_w,(h0,h4,h5))
v1=[gj(N,1) for N in (N0,N4,N5)]
v4=[gj(N,4) for N in (N0,N4,N5)]
det=v1[1]*v4[2]-v1[2]*v4[1]
assert det
c4=(-v1[0]*v4[2]+v1[2]*v4[0])/det
c5=(-v1[1]*v4[0]+v1[0]*v4[1])/det
h=[h0[i]+c4*h4[i]+c5*h5[i] for i in range(6)]
N=h_to_w(h)
assert gj(N,1)==0 and gj(N,4)==0

def pmul(a,b):
    out=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return out

def padd(a,b):
    return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
            for i in range(max(len(a),len(b)))]

def C4_poly(shift):
    out=[F(1)]
    for t in range(4):out=pmul(out,[F(shift-t),F(1)])
    return [x/24 for x in out]

H=[F(0)]*5
for i,a in enumerate(N):
    H=padd(H,[a*q**(-i)*v for v in C4_poly(4-i)])
assert len(H)==5
def peval(p,n):return sum(a*n**i for i,a in enumerate(p))
for n in range(1,30):assert gj(N,n)==q**n*peval(H,n)
assert peval(H,1)==peval(H,4)==0
assert peval(H,2)>0 and peval(H,3)>0 and peval(H,5)>0

# H=(n-1)(n-4)Q_2(n). Compute the exact quadratic by long division.
Q=[F(0)]*3
rem=H[:]
for i in (2,1,0):
    a=rem[i+2];Q[i]=a
    rem[i+2]-=a;rem[i+1]+=5*a;rem[i]-=4*a
assert all(x==0 for x in rem)
assert peval(Q,2)<0 and peval(Q,3)<0
assert peval(Q,5)>0 and Q[2]>0 and 10*Q[2]+Q[1]>0
for n in range(5,100):assert peval(Q,n)>0

# Compare the first five factorial moments to Poisson(R).
def gh_coeff(ell):
    return sum(h[i]*F(comb(4+ell-i,4))*q**(ell-i)/d**(5+ell-i)
               for i in range(min(ell,5)+1))
for ell in range(4):assert gh_coeff(ell)==R**ell/factorial(ell)
fourth=gh_coeff(4)-R**4/factorial(4)
assert fourth != 0
assert N[0]>0 and H[4]>0

# f(z)=G(1+z/R); pole factor is (1-a*z)^5.
a=q/(R*d)
Pz=[F(0)]*6
for j,hj in enumerate(h):
    Pz[j]=hj/(d**5*R**j)
assert Pz[0]==1 and a>0
print('R',R,'q',q,'a',a)
print('h numerator about w=1',h)
print('g0',N[0],'H coefficients ascending',H)
print('Q quadratic ascending',Q)
print('fourth coefficient difference',fourth)
print('f numerator P(z) ascending',Pz)
print('positive samples',[(n,peval(H,n)) for n in range(1,8)])
