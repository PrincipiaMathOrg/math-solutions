"""Exact rational certificate for the outer-arc matrix norm gap.

For s=sqrt(5+4r), c=cos(theta)<=21/25, Q11 and det(Q) are nonnegative,
where Q=lambda(r)^2*(1-b(r)/4)*I-N(z)^*N(z) and
N(z)=diag(1,1/sqrt(1+r))*M(z)*diag(1,sqrt(1+r)).
The proof below uses only rational polynomial arithmetic.
"""
from fractions import Fraction as Q
from math import comb

if not __debug__:
    raise SystemExit('Run without -O.')

class P:
    def __init__(self,d=None):
        if isinstance(d,P):self.d=d.d.copy()
        elif isinstance(d,dict):self.d={k:Q(v) for k,v in d.items() if v}
        else:self.d={(0,0):Q(d)} if d else {}
    def __add__(self,o):
        o=P(o);d=self.d.copy()
        for k,v in o.d.items():d[k]=d.get(k,Q(0))+v
        return P(d)
    __radd__=__add__
    def __neg__(self):return P({k:-v for k,v in self.d.items()})
    def __sub__(self,o):return self+-P(o)
    def __rsub__(self,o):return P(o)+-self
    def __mul__(self,o):
        o=P(o);d={}
        for (i,j),a in self.d.items():
            for (k,l),b in o.d.items():d[i+k,j+l]=d.get((i+k,j+l),Q(0))+a*b
        return P(d)
    __rmul__=__mul__
    def __truediv__(self,o):return self*P(Q(1,o))
    def __pow__(self,n):
        out=P(1)
        for _ in range(n):out=out*self
        return out
    def ds(self):return P({(i-1,j):i*v for (i,j),v in self.d.items() if i})
    def sub(self,s0,c0,csign=1):
        out=P()
        for (i,j),v in self.d.items():
            for a in range(i+1):
                for b in range(j+1):
                    out+=P({(a,b):v*comb(i,a)*s0**(i-a)*comb(j,b)*c0**(j-b)*csign**b})
        return out
    def div_r4(self):
        out={};rem={}
        for j in range(max((k[1] for k in self.d),default=0)+1):
            a={i:v for (i,jj),v in self.d.items() if jj==j and v}
            b={}
            while a and max(a)>=2:
                i=max(a);v=a[i]
                b[i-2]=b.get(i-2,Q(0))+v
                a[i]=0;a[i-2]=a.get(i-2,Q(0))+5*v
                a={k:x for k,x in a.items() if x}
            for i,v in b.items():out[i,j]=v
            for i,v in a.items():rem[i,j]=v
        return P(out),P(rem)

s=P({(1,0):1});c=P({(0,1):1})
N=s**3+3*s*s-5*s-7
P6=6*s**6+20*s**5+114*s**4-8*s**3-470*s*s+500*s+350
a_num=(s*s-5)*(3*s*s+6*s-5)
a_den=2*s*N
assert not (a_num.ds()*a_den-a_num*a_den.ds()-P6).d
assert [P6.sub(Q(2),Q(0)).d.get((j,0),Q(0)) for j in range(7)] == \
       [2254,4924,5258,2664,674,92,6]
r4=s*s-5
u4=s*s-1
Lden=2048*s**3
Lnum=32*s**3*N*N-r4*P6
r=r4/4
W=1+2*r*c+r*r
A2=1+4*r*c+4*r*r
Tnum=u4*(A2+W+r*r*u4/4)+r4*r4*W/4
Q11num=u4*Lnum-Lden*(u4*A2+r4*r4*W/4)
ds=[1,3,1,-1]
cos=[P(1),c,2*c*c-1,4*c**3-3*c]
det2=P()
for i in range(4):
    for j in range(4):det2+=ds[i]*ds[j]*r**(i+j)*cos[abs(i-j)]
Detnum=u4*Lnum*Lnum-Lden*Lnum*Tnum+Lden*Lden*u4*det2

q11, rem = Q11num.div_r4()
assert not rem.d
q11 = q11.sub(Q(2), Q(21,25), -1)  # w=s-2, t=21/25-c
assert len(q11.d)==17 and all(value > 0 for value in q11.d.values())

det, rem = Detnum.div_r4()
assert not rem.d
det, rem = det.div_r4()
assert not rem.d
det = det.sub(Q(2), Q(21,25), -1)
assert all(j <= 3 for _,j in det.d)
T = Q(46,25)
bernstein = []
for i in range(15):
    a = [det.d.get((i,j), Q(0)) for j in range(4)]
    bernstein.extend((a[0], a[0]+a[1]*T/3,
                      a[0]+2*a[1]*T/3+a[2]*T*T/3,
                      a[0]+a[1]*T+a[2]*T*T+a[3]*T*T*T))
assert all(value >= 0 for value in bernstein)
assert any(value > 0 for value in bernstein)


assert max(i for i,j in det.d) == 14

angle=Q(3,5)-Q(1,220)
assert 1-angle**2/2+angle**4/24 < Q(21,25)
print("Matrix bound verified. Positive terms:", len(q11.d),
      "nonnegative Bernstein coefficients:",len(bernstein))
