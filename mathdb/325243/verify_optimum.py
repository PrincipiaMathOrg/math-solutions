"""Type (5,5), order three. Check the exact global optimum using integers and fractions."""
from radius5 import (
    Q, comb, ev, trim, add, sub, mul, der, sc, powp, div, minor, triple
)
from functools import lru_cache

# Constant-first.  F(alpha)=0, R=P(alpha)/D(alpha).
F=(-22,327,-2016,6581,-11892,11052,-3760,-450)
P=(14,-96,216,-104,-90)
D=(4,-33,102,-133,60)
L=(0,1,2)
M=(1,2,4)
BOX=(Q(439,1000),Q(440,1000))
RBOX=(Q('9.16268878962'),Q('9.16268878963'))
stats=[0,0,0]

@lru_cache(None)
def bern(poly,lo,hi,n):
    """Degree-n Bernstein coefficients on [lo,hi]."""
    assert len(poly)<=n+1
    power=[(hi-lo)**j*sum(poly[i]*comb(i,j)*lo**(i-j) for i in range(j,len(poly)))
           for j in range(n+1)]
    return tuple(sum(power[j]*Q(comb(i,j),comb(n,j)) for j in range(i+1))
                 for i in range(n+1))

def coeffs(bi,box,rbox):
    n=max(map(len,bi))-1
    cols=[bern(p,*box,n) for p in bi]
    return tuple(c for row in zip(*cols) for c in bern(row,*rbox,len(row)-1))

def positive(bi,box,rbox=RBOX,depth=0):
    table=coeffs(bi,box,rbox)
    if min(table)>0:
        stats[0]+=1;stats[1]+=len(table);stats[2]=max(stats[2],depth)
        return
    assert depth<12, (bi,box,rbox,min(table))
    lo,hi=box
    mid=(lo+hi)/2
    positive(bi,(lo,mid),rbox,depth+1)
    positive(bi,(mid,hi),rbox,depth+1)

def orient(bi,sgn):
    return tuple(sc(p,sgn) for p in bi)

def identity(bi):
    # Substitute R=P/D, then clear D.
    a=add(*(mul(p,mul(powp(P,i),powp(D,len(bi)-1-i))) for i,p in enumerate(bi)))
    assert div(a,F)[1]==()

def root():
    lo,hi=BOX
    assert ev(F,lo)>0>ev(F,hi)
    positive((sc(der(F),-1),),BOX)
    for _ in range(70):
        mid=(lo+hi)/2
        if ev(F,mid)>0:lo=mid
        else:hi=mid
    positive((D,),(lo,hi))
    positive((sub(P,sc(D,RBOX[0])),),(lo,hi))
    positive((sub(sc(D,RBOX[1]),P),),(lo,hi))
    print("q in",lo,hi)
    print("R in",*RBOX)

def certify():
    root()
    assert minor(1,2)==(10,-20,10)
    for T in (L,M):
        b,z=triple(*T)
        for h in b:positive((h,),BOX)
        identity(z)
        positive(orient(tuple(der(p) for p in z),1 if T==L else -1),BOX)
    for n in (3,5):
        positive(triple(1,2,n)[1],BOX)
    print("Feasibility, both zero identities and strict derivative signs verified.")
    cases=[
        (0,439,L,1),
        (440,520,M,1),
        (520,620,(0,1,3),1),
        (620,780,L,1),
        (780,840,(0,1,30),1),
        (840,900,(0,1,50),1),
        (900,920,(0,60,-1),-1),
        (920,940,(0,80,-1),-1),
        (940,950,(0,100,-1),-1),
    ]
    for l,h,T,sgn in cases:
        b,z=triple(*T)
        box=(Q(l,1000),Q(h,1000))
        for p in b:positive((sc(p,sgn),),box)
        positive(orient(z,-sgn),box)
    print(len(cases),"closed bands verified outside the central box.")
    b,z=triple(4,8,9)
    t=Q(3,10)
    assert all(ev(p,t)>0 for p in b)
    assert not z[0]
    assert Q(3,7)*RBOX[1]/19<Q(21,100)
    small=tuple(-ev(p,t) for p in z[1:])
    positive((small,),(Q(0),Q(21,100)))
    print("Last range via a shorter radius verified.")
    print("Positive Bernstein tables, entries, maximum bisection depth:",*stats)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O.')
    certify()
