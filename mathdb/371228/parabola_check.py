"""Exact section volumes for occupied values of rounded concave differences.

Only the Python standard library is used. A point is (X,u,w). Every
constraint is an integral tuple (a,b,c,d) with a*X+b*u+c*w <= d.
The programs below never use a floating-point hull or tolerance.
"""
from fractions import Fraction as F
from itertools import combinations, product
from collections import defaultdict


def check(ok, detail='check failed'):
    if not ok:
        raise ArithmeticError(detail)


def side(h, p):
    a,b,c,d=h
    x,u,w=p
    return a*x+b*u+c*w-d


def adjacent(hits):
    """Two distinct vertices share an edge iff common normals have rank two."""
    for a,b in combinations(hits,2):
        if any(a[i]*b[j]!=a[j]*b[i] for i,j in ((0,1),(0,2),(1,2))):
            return True
    return False


def cut(poly, h):
    if not poly:
        return {}
    val={p:side(h,p) for p in poly}
    if min(val.values())>=0:
        return {}
    if max(val.values())<=0:
        return {p:(hs|{h} if val[p]==0 else hs) for p,hs in poly.items()}
    inside={p for p in poly if val[p]<0}
    outside={p for p in poly if val[p]>0}
    out={p:(hs|{h} if val[p]==0 else hs)
         for p,hs in poly.items() if p not in outside}
    for a,b in product(inside,outside):
        hs=poly[a]&poly[b]
        if not adjacent(hs):
            continue
        p=tuple((val[b]*s-val[a]*t)/(val[b]-val[a]) for s,t in zip(a,b))
        out[p]=hs|{h}
    check(len(out)>=4)
    return out


def initial(q):
    top=2*q*(q+1)
    planes=[(-1,0,0,-q),(1,0,0,top),(0,2,0,q),(0,0,-1,0),(0,-2,1,0)]
    poly={}
    for x,(u,w) in product((q,top),((0,0),(F(q,2),0),(F(q,2),q))):
        p=tuple(map(F,(x,u,w)))
        poly[p]=frozenset(h for h in planes if side(h,p)==0)
    return poly


def split(poly, j, q):
    """The pair at center j*q must fail, with ordinate measured from I_0."""
    d=abs(j)*q
    # Intervals [lo+l*u,hi+h*u], to be tested modulo X.
    lo,hi=d*(d-1),d*(d+1)
    l,h=(-2*(d-1),-2*d) if j>0 else (2*d,2*(d+1))
    inactive=cut(poly,(1,l-h,0,hi-lo))
    if inactive:
        yield inactive
    base=cut(poly,(-1,h-l,0,lo-hi))
    if not base:
        return
    first=max(0,min((lo+l*u-w)//x for x,u,w in base))
    last=max((hi+h*u-w)//x for x,u,w in base)
    for k in range(first,last+1):
        p=cut(cut(base,(-k,l,-1,-lo)),(k,-h,1,hi))
        if p:
            yield p


def pieces(q, verbose=False):
    polys=[initial(q)]
    for d in range(1,q+2):
        for j in (d,-d):
            polys=[p for poly in polys for p in split(poly,j,q)]
            if verbose:
                print('q',q,'center',j*q,'pieces',len(polys))
    return polys


def cross(o,a,b):
    return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])


def area(points):
    def chain(data):
        stack=[]
        for p in data:
            while len(stack)>=2 and cross(stack[-2],stack[-1],p)<=0:
                stack.pop()
            stack.append(p)
        return stack[:-1]
    order=sorted(set(points))
    if len(order)<3:
        return F(0)
    hull=chain(order)+chain(reversed(order))
    return sum((cross(hull[0],a,b) for a,b in zip(hull[1:],hull[2:])),F(0))/2


def section(poly, x):
    pts=[(u,w) for t,u,w in poly if t==x]
    for a,b in combinations(poly,2):
        if (a[0]-x)*(b[0]-x)<0 and adjacent(poly[a]&poly[b]):
            pts.append(tuple(((b[0]-x)*s+(x-a[0])*t)/(b[0]-a[0])
                             for s,t in zip(a[1:],b[1:])))
    return area(pts)


def interpolate(a,b,left,mid,right):
    A=2*(left+right-2*mid)/(b-a)**2
    B=(right-left)/(b-a)-A*(b+a)
    C=left-a*(B+a*A)
    return (A,B,C)


def polynomial(coeff,x):
    a,b,c=coeff
    return (a*x+b)*x+c


def table(q, verbose=False):
    events=defaultdict(lambda:[F(0)]*3)
    events[F(q)]
    events[F(2*q*(q+1))]
    for p in pieces(q,verbose):
        knots=sorted({pt[0] for pt in p})
        for a,b in zip(knots,knots[1:]):
            abc=interpolate(a,b,section(p,a),section(p,(a+b)/2),section(p,b))
            check(polynomial(abc,(2*a+b)/3)==section(p,(2*a+b)/3))
            for i,r in enumerate(abc):
                events[a][i]+=r
                events[b][i]-=r
    co=[F(0)]*3
    rows=[]
    cuts=sorted(events)
    for a,b in zip(cuts,cuts[1:]):
        co=[x+y for x,y in zip(co,events[a])]
        if rows and rows[-1][2]==tuple(co):
            rows[-1]=(rows[-1][0],b,tuple(co))
        else:
            rows.append((a,b,tuple(co)))
    check(all(v+e==0 for v,e in zip(co,events[cuts[-1]])))
    check(polynomial(rows[0][2],F(q))==F(q*q,4))
    check(polynomial(rows[-1][2],F(2*q*(q+1)))==0)
    for (_,b,f),(c,_,g) in zip(rows,rows[1:]):
        check(b==c and polynomial(f,b)==polynomial(g,b))
    return rows


def coefficients(q, rows, alpha=F(1,3)):
    out=defaultdict(F)
    out[rows[-1][1]]+=1
    out[F(q)]+=alpha/(2*(1-alpha))
    for a,b,(A,B,C) in rows:
        for x,sign in ((a,1),(b,-1)):
            out[x]+=sign*(1-2*B/q+(2*A/q)*x*alpha/(1-alpha)
                          -(2*C/q)/x*alpha/(1+alpha))
    return {x:z for x,z in sorted(out.items()) if z}


def from_jumps(q, rows, alpha=F(1,3)):
    """Check continuity of area and derivative, then integrate from jumps."""
    prev=(-F(1,4), F(q,2), F(0))
    result={}
    for x,_,abc in rows+[(rows[-1][1],None,(F(0),F(0),F(0)))]:
        da,db,dc=(a-b for a,b in zip(abc,prev))
        check(db==-2*x*da and dc==x*x*da, ('smooth join',q,x))
        if da:
            result[x]=4*x*da/(q*(1-alpha*alpha))
        prev=abc
    return result


def cube_bound(x, places):
    """Enclose x^(-1/3) with consecutive points of a decimal lattice."""
    base=10**places
    num=base**3*x.denominator
    den=x.numerator
    a,b=0,base+1
    check(den*b**3>num)
    while a+1<b:
        m=(a+b)//2
        if den*m**3<=num:
            a=m
        else:
            b=m
    check(den*a**3<=num<den*b**3)
    return F(a,base),F(b,base)


def display_constant(co, places=18):
    lo=hi=F(0)
    for x,z in co.items():
        a,b=cube_bound(x,places+6)
        lo+=min(a*z,b*z)
        hi+=max(a*z,b*z)
    scale=10**places
    k=int(lo*scale)
    check(0<lo<hi<F(k+1,scale))
    print('constant between',f'{k//scale}.{k%scale:0{places}d}',
          'and',f'{(k+1)//scale}.{(k+1)%scale:0{places}d}')


def direct(X,q):
    """Independent check using translated arcs on a circle at fixed X."""
    # U is on [0,q] here. The interval endpoints after removing U^2
    # are a^2 - 2aU, for both endpoints a of each selected pair.
    slopes={F(0)}
    for j in range(-q-2,q+4):
        slopes.update({q*j-F(1,2),q*j+F(1,2)})
    lines=set()
    for a in slopes:
        h0,h1=a*a,a*a-2*a*q
        for k in range(min(h0,h1)//X-1,max(h0,h1)//X+1):
            lines.add((-2*a,h0-k*X))
    cuts={F(0),F(q)}
    for (a,b),(c,d) in combinations(lines,2):
        if a!=c:
            u=(d-b)/(a-c)
            if 0<u<q and 0<=a*u+b<=X:
                cuts.add(u)
    cuts=sorted(cuts)
    covered=F(0)
    for u0,u1 in zip(cuts,cuts[1:]):
        u=(u0+u1)/2
        arcs=[]
        for j in range(-q-2,q+4):
            a=q*j-F(1,2)
            b=a+1
            mn,mx=sorted((a*a-2*a*u,b*b-2*b*u))
            if mx-mn>=X:
                continue
            start=mx%X
            end=start+(X-(mx-mn))
            arcs.append((start,min(end,X)))
            if end>X:
                arcs.append((F(0),end-X))
        last=size=F(0)
        for a,b in sorted(arcs):
            size+=max(F(0),b-max(a,last))
            last=max(last,b)
        covered+=(u1-u0)*size
    return covered/(q*X)


def verify(q):
    rows=table(q)
    co=coefficients(q,rows)
    for a in [F(1,3), F(2,5), F(3,7), F(4,9), F(47,100)]:
        check(from_jumps(q,rows,a)==coefficients(q,rows,a), ('jump sum',q,a))
    print('q =',q)
    print('left right A B C')
    for a,b,abc in rows:
        print(a,b,*abc)
    print('coefficients of X^(-1/3):')
    for x,z in co.items():
        print(x,z)
    display_constant(co)
    xs={F(q,2),F(3*q*(q+1))}
    for a,b,abc in rows:
        xs.update((a,b,(a+b)/2,(3*a+b)/4,(a+3*b)/4))
    for x in sorted(xs):
        pred=x/(2*q) if x<=q else F(1)
        for a,b,abc in rows:
            if a<=x<=b:
                pred=1-2*polynomial(abc,x)/(q*x)
        obs=direct(x,q)
        check(pred==obs,(q,x,pred,obs))
    print('verified by independent circle sweep at',len(xs),'rational sections')


def plot():
    """TikZ for the cover. Only the final coordinates are rounded."""
    for q,color in [(1,'navy'),(2,'teal')]:
        rows=table(q)
        print(r'\draw['+color+r',line width=1.4pt] plot coordinates {')
        for i in range(181):
            t=F(i,100)
            x=1/t**3 if t else F(2*q*(q+1))
            p=x/(2*q) if x<=q else F(1)
            for a,b,abc in rows:
                if a<=x<=b:
                    p=1-2*polynomial(abc,x)/(q*x)
            print('(%.6f,%.7f)'%(t,p))
        print('};')


if __name__=='__main__':
    import sys
    if sys.argv[1:]==['--plot']:
        plot()
    else:
        for q in (1,2):
            verify(q)
