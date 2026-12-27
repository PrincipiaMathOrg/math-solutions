"""Independent exact audit of radius5.py. Read-only imports; no cache files."""
import sys
sys.dont_write_bytecode=True
from fractions import Fraction as Q
from math import comb, factorial
if not __debug__: raise SystemExit('Run without -O.')
import radius5 as cert
import verify_optimum as orig

def norm(a):
 a=list(map(Q,a))
 while a and not a[-1]:a.pop()
 return a

def plus(a,b):
 out=[Q(0)]*max(len(a),len(b))
 for i,x in enumerate(a):out[i]+=x
 for i,x in enumerate(b):out[i]+=x
 return norm(out)

def times(a,b):
 out=[Q(0)]*max(0,len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):out[i+j]+=x*y
 return norm(out)

def scale(a,c):return norm([x*c for x in a])
def power(a,n):
 out=[Q(1)]
 for _ in range(n):out=times(out,a)
 return out

def divide(a,b):
 a=norm(a);b=norm(b);out=[Q(0)]*max(0,len(a)-len(b)+1)
 while a and len(a)>=len(b):
  n=len(a)-len(b);u=a[-1]/b[-1];out[n]=u
  a=plus(a,[Q(0)]*n+scale(b,-u))
 return norm(out),a

def evaluate(a,x):return sum(c*x**i for i,c in enumerate(a))
def derivative(a):return [i*a[i] for i in range(1,len(a))]

def row_direct(n,i):
 # Expand (w-1)^i/(1-qw)^5 in w, then remove q^(n-top).
 top=min(n,5) if n>=0 else 5
 out=[Q(0)]*(top+1)
 for wdegree in range(i+1):
  if n>=0 and wdegree>n:continue
  numerator=comb(i,wdegree)*(-1)**(i-wdegree)
  denominator=comb(n-wdegree+4,4) if n>=0 else 1
  out[top-wdegree]+=numerator*denominator
 return norm(out)

def data_direct(n):
 # Build each known Taylor coefficient of N at w=1 from exp(R(w-1))(1-qw)^5.
 cs=[[Q(0)] for _ in range(4)]
 for i in range(4):
  for j in range(i+1):
   r=row_direct(n,i)
   d=times([0]*(i-j)+[(-1)**(i-j)*comb(5,i-j)],power([1,-1],5-i+j))
   cs[j]=plus(cs[j],scale(times(r,d),Q(6,factorial(j))))
 return row_direct(n,4),row_direct(n,5),cs

def minor_direct(i,j):
 a,b,_=data_direct(i);c,d,_=data_direct(j)
 return plus(times(a,d),scale(times(b,c),-1))

def positive_factor(raw,reduced):
 if not norm(raw):assert not norm(reduced);return
 fac,rem=divide(raw,reduced);assert not rem
 while fac and fac[0]==0:fac=fac[1:]
 while evaluate(fac,Q(1))==0:
  fac,rem=divide(fac,[1,-1]);assert not rem
 assert len(fac)==1 and fac[0]>0,fac

def triple_direct(T):
 i,j,k=T
 co=[minor_direct(j,k),minor_direct(k,i),minor_direct(i,j)]
 zz=[]
 for ell in range(4):
  z=[]
  for n,c in zip(T,co):z=plus(z,times(c,data_direct(n)[2][ell]))
  zz.append(z)
 return co,zz

def bern_direct(a,lo,hi,n):
 # Direct power-to-Bernstein coefficient formula, no calls to certificate transform.
 return [sum(a[k]*comb(k,j)*lo**(k-j)*(hi-lo)**j*Q(comb(i,j),comb(n,j))
             for k in range(len(a)) for j in range(min(i,k)+1)) for i in range(n+1)]

checks=0
def positive_bi(bi,box,rbox=orig.RBOX):
 global checks
 n=max(map(len,bi))-1;m=len(bi)-1
 cols=[bern_direct(a,*box,n) for a in bi]
 for i in range(n+1):
  assert min(bern_direct([cols[j][i] for j in range(m+1)],*rbox,m))>0
 checks+=1

cases=[(0,439,(0,1,2),1),(440,520,(1,2,4),1),(520,620,(0,1,3),1),
 (620,780,(0,1,2),1),(780,840,(0,1,30),1),(840,900,(0,1,50),1),
 (900,920,(0,60,-1),-1),(920,940,(0,80,-1),-1),(940,950,(0,100,-1),-1)]
Ts={(0,1,2),(1,2,4),(1,2,3),(1,2,5),(4,8,9)}|{x[2] for x in cases}
ns={n for T in Ts for n in T}
for n in ns:
 d=data_direct(n);e=cert.data(n)
 assert d[0]==list(e[0]) and d[1]==list(e[1])
 assert d[2]==[list(x) for x in e[2]]
for T in Ts:
 co,zz=triple_direct(T);rc,rz=cert.triple(*T)
 for a,b in zip(co,rc):positive_factor(a,b)
 common=None
 for a,b in zip(zz,rz):
  positive_factor(a,b)
  if norm(a):
   fac,rem=divide(a,b)
   if common is None:common=fac
   else:assert fac==common

# Independently validate the exact central algebraic identities.
for T,sgn in [((0,1,2),1),((1,2,4),-1)]:
 co,z=cert.triple(*T)
 for a in co:positive_bi((a,),orig.BOX)
 poly=[]
 for j,a in enumerate(z):poly=plus(poly,times(a,times(power(orig.P,j),power(orig.D,3-j))))
 assert not divide(poly,orig.F)[1]
 positive_bi([scale(derivative(a),sgn) for a in z],orig.BOX)
for n in (3,5):positive_bi(cert.triple(1,2,n)[1],orig.BOX)
for lo,hi,T,sgn in cases:
 co,z=cert.triple(*T);box=(Q(lo,1000),Q(hi,1000))
 for a in co:positive_bi((scale(a,sgn),),box)
 positive_bi([scale(a,-sgn) for a in z],box)
co,z=cert.triple(4,8,9);q=Q(3,10)
assert all(evaluate(a,q)>0 for a in co) and not z[0]
small=[-evaluate(a,q) for a in z[1:]]
positive_bi((small,),(Q(0),Q(21,100)))
assert Q(3,7)*orig.RBOX[1]/19<Q(21,100)

lo,hi=orig.BOX
assert evaluate(orig.F,lo)>0>evaluate(orig.F,hi)
positive_bi((scale(derivative(orig.F),-1),),orig.BOX)
for _ in range(80):
 mid=(lo+hi)/2
 if evaluate(orig.F,mid)>0:lo=mid
 else:hi=mid
positive_bi((orig.D,),(lo,hi))
positive_bi((plus(orig.P,scale(orig.D,-orig.RBOX[0])),),(lo,hi))
positive_bi((plus(scale(orig.D,orig.RBOX[1]),scale(orig.P,-1)),),(lo,hi))
print('PASS:',len(ns),'direct rows;',len(Ts),'direct triples;',checks,'independent positive Bernstein tables')
print('q midpoint ~',float((lo+hi)/2))
print('R enclosure:',*orig.RBOX)
print('Central oriented minors:',cert.triple(0,1,2)[0],cert.triple(1,2,4)[0])
