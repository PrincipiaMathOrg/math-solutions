"""Exact scalar checks for the centered uniform-sum inequality."""
from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

# Polynomials in n-80, in increasing order of powers.
class Poly:
    def __init__(self,c):
        if isinstance(c,Poly):
            self.a=c.a
        elif isinstance(c,(list,tuple)):
            self.a=tuple(map(Q,c))
        else:
            self.a=(Q(c),)
    def __add__(self,x):
        b=Poly(x).a
        z=[Q(0)]*max(len(self.a),len(b))
        for i,a in enumerate(self.a):z[i]+=a
        for i,v in enumerate(b):z[i]+=v
        return Poly(z)
    __radd__=__add__
    def __neg__(self):return Poly([-a for a in self.a])
    def __sub__(self,x):return self+-Poly(x)
    def __rsub__(self,x):return Poly(x)+-self
    def __mul__(self,x):
        b=Poly(x).a
        z=[Q(0)]*(len(self.a)+len(b)-1)
        for i,a in enumerate(self.a):
            for j,v in enumerate(b):z[i+j]+=a*v
        return Poly(z)
    __rmul__=__mul__
    def __pow__(self,k):
        z=Poly(1)
        for _ in range(k):z=z*self
        return z

def pos(f):
    assert f.a[0]>0 and min(f.a)>=0,f.a
    return len(f.a)

# The standardized tilted uniform has sixth moment at most 1024.
assert sum(Q(4)**i/factorial(i) for i in range(16))>54
assert Q(1,16)-Q(54,53**2)>Q(1,25)
assert 1-Q(16*54,53**2)>Q(".69")
assert Q(4,53)<Q(".08")
d=Q(".08")
b6=265+6*d*44+15*d**2*9+20*d**3*2+15*d**4+d**6
assert b6/(Q(53,54)*Q(".69")**3)<1024
assert 5**4<1024

# sinc(x)^2 (1+x^2/3) <= 1. For u=x^2 <= 3/2 check the
# Taylor upper bound by mapping u=(3/2)*z/(1+z), z>=0.
z=Poly([0,1])
u=Q(3,2)*z
a=1+z
p=a**5-(a**2-Q(1,6)*u*a+Q(1,120)*u**2)**2*(a+Q(1,3)*u)
assert min(p.a)>=0 and p.a[-1]>0

n=80+z
# A_n/J_n >= (8n-17)/(8(n-1)) by telescoping in steps of two.
c=pos((n-1)*(2*n+3)*(2*n+5)*(8*n-1)*8*(n-1)
      -4*n*(n+1)*(n+2)*(8*n-17)*8*(n+1))

# Lower bound for the middle normalized integral divided by J_n.
# Its affine dependence on the squared skewness allows two endpoint tests.
for g in [0,4]:
    h=n+Q(3,2)
    r=n+Q(5,2)
    v=(n-3)*(n-5)*(n-7)*(n-9)
    den=8*(n-1)*h*r*v
    num=((8*n-17)*(h*r+Q(1+g,8)*r-Q(1024,48))*v
         -8*(n-1)*h*r*(Q(5*g,24)*n*(n-1)*(n-2)+Q(15,8)*(n-9)))
    c+=pos(den)+pos(num)
    c+=pos((n+2)**2*num**2*n*(n-3)-n**2*den**2*(n-1)*(n-2))
print("PASS: scalar and tail estimates,",c,"power coefficients")
