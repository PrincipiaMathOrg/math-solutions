"""Rational checks for the uniform estimates in Ultra.tex. No floating-point tests."""
from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise SystemExit("Run without -O.")

R, T, J = Q(220), Q(324), Q(481)
# The three real parameter ranges and the saddle defect.
assert Q(".46")*Q("479.5") > R
assert Q(".14")*1601 > R
assert Q(".70")*Q("319.5") > R
assert Q(11,4)*(1/T+1/J)+Q(1,2)/J*Q(2,3) < Q(".02")
assert (1-Q(1,20))*(1-Q(1,15)) > Q(".88")
assert 3/T < Q("1.2")*Q(".018")
assert 3*Q(".88")**2/(1+Q("4.5")/Q("319.5")) > 1
assert R*Q(".018")>1
assert 1+Q(".5")/J < Q("1.002")

# Logarithmic derivatives of the amplitude on the central arc.
h=Q("1.06")
assert Q(41,40)**2 < h
assert Q(41,40)*Q(56,125)<Q(".46")
assert Q(3,2)*h**2 < Q("1.69")
assert h**2/4<Q(".281")
assert h**2*Q(9,16) < Q(".64")
assert Q("1.5")*Q(".281")+Q(".281")*h+h*Q("1.69")/2 < Q("1.62")
def moments(a):
    return (5*h*a, 5*h*(a*a+Q(".64")),
            5*h*(a**3+3*a*Q(".64")+Q("1.62")))
assert all(u<v for u,v in zip(moments(h),(6,10,27)))
assert all(u<v for u,v in zip(moments(3*h/2)[1:],(Q("17.5"),48)))
c1,c2,c3=Q("2.03"),Q("1.55"),Q("2.13")
assert 2+6/R<c1 and Q("1.5")+10/R<c2 and 2+27/R<c3
assert Q(11,4)/(2*R)+Q(".36")*c3/24<Q(".04")
phi=Q(".26")
assert c2/6<phi
assert c1*Q("1.002")<Q("2.04") and c2*Q("1.002")/2<Q(".78")
assert Q("1.2")+(Q("1.25")+Q("17.5")/T+c2*Q("1.002")*Q(2,3))/Q(".18")<15
assert Q("1.2")+(2+48/T+c3*Q("1.002")*Q(2,3))/Q(".18")<22

# Outer arc, discarded branch, Cauchy circle and Fourier projection.
t=Q(".61")
assert Q(1,2)+Q(1,2)*(1-t*t/2)>Q(".9")**2
assert Q("1.03")**4*(1-t*t/4)>1
assert 1-(3*t/2)**2/2>Q(1,2)
assert 3*Q(".9")**2/3>Q(".8")
assert 3/R+Q(55,107)/R-R/8+Q(3,4)<-Q(".12")*R
assert 30*(2+Q("1.002"))<100 and 2*Q(22,7)*200**2<520**2
def exp_lower(t):
    return sum(t**j/factorial(j) for j in range(110))
assert exp_lower(Q(".12")*R)**2>Q(260000)**2*R**5
assert Q(5,2)/R<Q(".12")

# Truncated lower moments and full upper moments.
I2,I4,I6,I8=Q("1.14"),Q("3.70"),Q("20.1"),Q(153)
for bound,power,sq in [(I2,3,1),(I4,5,9),(I6,7,225),(I8,9,11025)]:
    assert bound**2*Q(".92")**power>sq
for base,power in [(Q(".96"),1),(Q(".89"),3)]:
    assert (base+Q(".0001"))**2*Q("1.08")**power<1
    assert 3**2*Q(".54")**power>1
assert exp_lower(Q(".27")*Q(".36")*R)>30000

# Scaled projection estimates including the neglected terms.
eps=Q(".002")
p0=Q(".96")-(Q(".78")*I2+Q("2.04")*phi*I4+phi**2*I6/2)/R-eps/R**2
pd=Q("2.54")*I2+phi*I4+eps/R
w0=Q("7.5")*I2+phi*I4+eps
wd=Q(".89")-((Q(1,6)+Q("7.5")/2+Q(22,6))*I4+8*phi*I6+phi**2*I8/2)/R-eps
assert p0>Q(".93") and pd<4 and w0<10 and wd>Q(".53")
assert Q(".93")*Q(".53")-40/R>0
print("PASS: rational estimates and determinant margin")
print("Bounds on P0, R|P0-P(-1)|, R|W0|/g, R(W(-1)-W0)/g")
print(">",p0," ; <",pd," ; <",w0," ; >",wd)
