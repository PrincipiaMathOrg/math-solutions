"""Polynomial and complex-disk bounds used on the central arc."""
from fractions import Fraction as Q
from math import comb
from calculus import X, Y, L, H, Na, Nu, add, mul, scale, table, divide, value, polys

if not __debug__:
    raise SystemExit("Run without -O.")

B = table(polys[0])[0]
C = divide(add(scale(L,3),scale(mul(Y,Na),-1)),X)
gap = divide(add(scale(mul(Na,C),2),scale(B,-3)),Y)

def positive(p,lo=Q(0),hi=Q(56,125)):
    # Power coefficients after putting x=lo+(hi-lo)t, followed by Bernstein conversion.
    n = len(p)-1
    a = [(hi-lo)**i*sum(v*comb(j,i)*lo**(j-i) for j,v in enumerate(p) if j>=i)
         for i in range(n+1)]
    b = [sum(a[i]*Q(comb(j,i),comb(n,i)) for i in range(j+1)) for j in range(n+1)]
    if min(b)<=0:
        assert hi-lo>Q(1,10**5), (p,lo,hi)
        mid = (lo+hi)/2
        return positive(p,lo,mid)+positive(p,mid,hi)
    return len(b)

checks = 0
for p in (L,H,Na,Nu,C,B,
          add(scale(H,3),scale(mul(Y,Nu),-1))[1:],
          add(scale(mul(L,gap),5),scale(mul(Na,Na,C),-1)),
          add(mul(Na,Na,C),scale(mul(L,gap),-2))):
    checks+=positive(p)

# b/(3/2-a)>46/100, b>14/100 or b/a>7/10, respectively.
checks+=positive(add(scale(mul(Y,B),100),scale(mul(L,C),-92)),Q(0),Q(1,5))
checks+=positive(add(scale(mul(X,Y,B),100),scale(mul(L,L),-56)),Q(1,5),Q(21,50))
checks+=positive(add(scale(mul(X,B),10),scale(mul(L,Na),-14)),Q(21,50))
# b <= 3 (1+3r/2)(rs/2)/lambda^2, s=1/x.
# RHS = 3(3-7x^2)*Y*x/(L^2), since 1+3r/2=(3-7x^2)/(8x^2).
checks+=positive(add(scale((3,0,-7),12),scale(B,-1)))
for (p,num),d in zip(polys[2:],(2,2,3)):
    checks+=positive(p)+positive(num)+positive(divide(add(scale(p,d),scale(mul(Y,num),-1)),X))
print("Positive real Bernstein coefficients:",checks)

def disk(p,c,h):
    # Return a lower and an upper bound for |p| in the disk of center c and radius h.
    n = len(p)-1
    a = [sum(p[j]*comb(j,i)*c.numerator**(j-i)*c.denominator**(n-j)
             for j in range(i,n+1)) for i in range(n+1)]
    center = abs(Q(a[0],c.denominator**n))
    error = sum(abs(Q(a[i],c.denominator**(n-i)))*h**i for i in range(1,n+1))
    return center-error,center+error

def disks(n=448):
    assert 5*Q(56,125)**2>1
    assert Q(41,40)**4*Q(91,100)>1
    assert Q(9,10)**2 < Q(82,100)
    assert Q(3,5)*Q(41,40)/(1+Q(9,10))<Q(7,20)
    bounds = [(Q(2),Q(3,2),Q(2),Q(5,4),Q(2))]+[(Q(4),Q(4),Q(4),Q(2),Q(2))]*4
    grids=[table(p) for p in polys]
    high=[[0]*5 for _ in polys]
    for i in range(n):
        lo,hi=(Q(56*j,125*n) for j in (i,i+1))
        c,h=(lo+hi)/2,(hi-lo)/2
        radius=h+Q(7,20)*hi*(1-5*lo*lo)
        assert radius>0
        DL=disk(L,c,h)[1]
        a0=disk(Na,c,h)[0]/(2*DL)
        b0=disk(B,c,h)[0]/(4*DL**2)
        assert a0>0 and b0>0
        for u,((den,_),g) in enumerate(zip(polys,grids)):
            z=2*disk(den,c,radius)[0]
            assert z>0
            for j,p in enumerate(g):
                top=disk(p,c,radius)[1]
                if j<3:
                    ratio=top*Q(41,40)**3/(z**(j+2)*b0)
                else:
                    ratio=top*Q(41,40)**4/(z**j*a0**2)
                high[u][j]=max(high[u][j],ratio)
                assert ratio<bounds[u][j], (i,u,j,float(ratio))
    print("Disks:",n,"rational ratio checks:",n*5*len(polys))
    print("Round up maxima to thousandths:")
    for row in high:
        print([-((-v*1000)//1) for v in row])

if __name__ == "__main__":
    disks()
