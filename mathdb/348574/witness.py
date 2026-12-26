"""Exact counterexample to the proposed radius-truncation constant.

The two upward jumps have heights 1/4 and 1, separated by 45 lattice
steps. A reflected pair of downward jumps creates a 213-point supported
function. Every maximal average is compared exactly as a Fraction. Powers
x^(3/4) receive rational bounds of width 10^-12 using integer fourth roots.
"""
from collections import Counter
from fractions import Fraction as F
from math import isqrt

R,d,a=60,45,F(1,4)
def f(n):
    if n<=0:return F(0)
    if n<=d:return a
    return 1+a

values=[]
for n in range(-R-2,d+R+4):
    total=f(n)
    best=total
    for r in range(1,R+1):
        total+=f(n-r)+f(n+r)
        avg=total/F(2*r+1)
        if avg>best:best=avg
    values.append(best)
jumps=[values[i+1]-values[i] for i in range(len(values)-1)]
assert all(v>=0 for v in jumps)
jumps=[v for v in jumps if v>0]
assert sum(jumps)==1+a

Q=10**12
def power_bounds(x):
    """Rational bounds for x^(3/4), each interval of width 1/Q."""
    if x==0:return F(0),F(0)
    numerator=x.numerator**3*Q**4
    denominator=x.denominator**3
    k=isqrt(isqrt(numerator//denominator))
    assert k**4*denominator<=numerator<(k+1)**4*denominator
    low=F(k,Q)
    return low,low if k**4*denominator==numerator else F(k+1,Q)

local_lower=sum((power_bounds(x)[0] for x in jumps),F(0))
local_upper=sum((power_bounds(x)[1] for x in jumps),F(0))
small_upper=power_bounds(F(1,2*R+1))[1]
large_upper=power_bounds(F(R+1,2*R+1))[1]
A_upper=large_upper+R*small_upper
a_upper=power_bounds(a)[1]
gap=local_lower-A_upper*(1+a_upper)
assert gap>0

L=168
assert L-d>2*R+2
def finite_f(n):
    if n<=0 or n>L+d:return F(0)
    if n<=d or n>L:return a
    return 1+a

finite_values=[]
for n in range(-R-2,L+d+R+4):
    total=finite_f(n)
    best=total
    for r in range(1,R+1):
        total+=finite_f(n-r)+finite_f(n+r)
        avg=total/F(2*r+1)
        if avg>best:best=avg
    finite_values.append(best)
finite_jumps=[abs(finite_values[i+1]-finite_values[i])
              for i in range(len(finite_values)-1)]
finite_jumps=[x for x in finite_jumps if x>0]
assert Counter(finite_jumps)==Counter({x:2*c for x,c in Counter(jumps).items()})
assert len(finite_jumps)==2*len(jumps)
assert sum(finite_jumps)==2*(1+a)
input_jumps=[a,F(1),F(1),a]
assert sum(power_bounds(x)[0] for x in finite_jumps)==2*local_lower
assert sum(power_bounds(x)[1] for x in input_jumps)==2*(1+a_upper)
finite_gap=2*gap
assert finite_gap>0

print('R,d,a,p',R,d,a,'3/4')
print('jump count',len(jumps),'groups',[(str(k),v) for k,v in sorted(Counter(jumps).items())])
print('local lower',float(local_lower),'local upper',float(local_upper))
print('A upper',float(A_upper),'a^p upper',float(a_upper))
print('local strict gap lower',float(gap))
print('finite support size',L+d,'output jumps',len(finite_jumps))
print('finite output cost = 2 * local output cost: verified by exact jump multiset')
print('finite input cost = 2 * (1 + a^(3/4)): verified by exact slopes')
print('finite strict gap lower',float(finite_gap))
