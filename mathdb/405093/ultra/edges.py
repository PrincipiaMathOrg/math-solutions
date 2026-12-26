"""Four path-count polynomials. Exact binomial normalization at the two edges."""
from argparse import ArgumentParser
from time import monotonic
from itertools import zip_longest

CLASSES = "TQCV"
M0 = 1600

def ulc(x, y, z, k, degree):
    return (k+3)*(degree-k)*y*y - (k+4)*(degree-k+1)*x*z

def advance(b, q):
    # b=(T-Q)/z^3 and q=Q/z^3
    n = max(len(b)+2, len(q)+1)
    b = b + [0]*(n-len(b)+2)
    q = q + [0]*(n-len(q)+2)
    u = [b[i]+2*b[i-1]+q[i-1] for i in range(n)]
    v = [b[i-1]+b[i-2]+q[i]+q[i-1] for i in range(n)]
    while u[-1] == 0:
        u.pop()
    while v[-1] == 0:
        v.pop()
    return u,v

def ordinary(b,q,kind):
    if kind=="Q":
        return q[:]
    if kind=="T":
        return [x+y for x,y in zip_longest(b,q,fillvalue=0)]
    c = [x+y for x,y in zip(b+[0],[0]+b)]
    if kind=="C":
        return c
    assert kind=="V"
    return [x+y+2*z for x,y,z in zip_longest(c,b,q,fillvalue=0)]

def offset(parity,kind):
    return 1+parity*(1+int(kind in "CV"))

def newton(values,degree,label):
    # Test Δ^i at the first index, then one difference beyond the degree.
    assert len(values) == degree+2, label
    assert values[0] > 0, label
    for i in range(degree+1):
        assert values[0] >= 0, (label,i,values[0])
        values = [y-x for x,y in zip(values,values[1:])]
    assert values == [0], label
    return degree+1

def begin(i):
    return (i+2)//3

def finite(kmax=320,classes=CLASSES,m0=M0):
    assert m0 >= 2*(begin(kmax)+2*kmax+2)+1
    b,q = [2],[0,1]
    vals = {(c,e,k):[] for c in classes for e in (0,1) for k in range(1,kmax+1)}
    direct = 0
    for m in range(m0+1):
        n,e = divmod(m,2)
        for c in classes:
            a = ordinary(b,q,c)
            d = 3*n+offset(e,c)
            assert len(a)==d+1 and all(x>0 for x in a[(c=="Q"):])
            assert (a[0]==0)==(c=="Q")
            for k in range(1,d):
                v=ulc(a[k-1],a[k],a[k+1],k,d)
                assert v>0, (m,c,k)
                direct+=1
                if k<=kmax and begin(k)<=n<=begin(k)+2*k+2:
                    vals[c,e,k].append(v)
        b,q=advance(b,q)
    total=0
    for label,v in vals.items():
        total+=newton(v,2*label[2]+1,label)
    print("Rows 0..%s:"%m0,direct,"strict differences. Low Newton coefficients:",total,flush=True)

def next_pair(p,q):
    # Multiplication by the reversed two-step matrix.
    n=len(p)
    p=p+[0,0,0]
    q=q+[0,0,0]
    a=[p[i]+5*p[i-1]+4*p[i-2]+p[i-3]+3*q[i]+2*q[i-1] for i in range(n)]
    b=[3*p[i-1]+5*p[i-2]+2*p[i-3]+q[i]+2*q[i-1]+2*q[i-2]+q[i-3] for i in range(n)]
    return a,b

def extract(p,q,e,c,j):
    u=p[j]
    v=p[j-1] if j else 0
    if c=="V":
        return u+2*v+2*q[j]
    if c=="C":
        return u+v
    if c=="T":
        return p[j-1+e]+q[j+e] if j+e else q[0]
    assert c=="Q"
    return q[j+e]

def reversed_rows(nmax,width,e):
    p,q=[0]*width,[0]*width
    if e:
        p[:3],q[:3]=[1,4,2],[0,3,3]
    else:
        p[0],q[0]=2,1
    for n in range(nmax+1):
        if e:
            assert q[0]==0
        yield n,p,q
        p,q=next_pair(p,q)

def check_reversal():
    b,q=[2],[0,1]
    test=[reversed_rows(32,105,e) for e in (0,1)]
    for m in range(66):
        e=m%2
        n,p,u=next(test[e])
        for c in CLASSES:
            a=ordinary(b,q,c)
            assert a[::-1]==[extract(p,u,e,c,j) for j in range(len(a))]
        b,q=advance(b,q)
    print("Direct and reversed recurrences agree on 66 rows, all four classes.",flush=True)

def bound(j,e,c):
    return 4*j+3+4*int(e and c in "TQ")

def upper(start,end,e,classes):
    vals={(j,c):[] for j in range(start,end+1) for c in classes}
    for n,p,q in reversed_rows(begin(end)+4*end+8,end+3,e):
        if n<begin(start):
            continue
        for c in classes:
            d=3*n+offset(e,c)
            arr=[extract(p,q,e,c,j) for j in range(start-1,end+2)]
            for j in range(start,end+1):
                if begin(j)<=n<=begin(j)+bound(j,e,c)+1:
                    i=j+1-start
                    vals[j,c].append(ulc(arr[i+1],arr[i],arr[i-1],d-j,d))
    return sum(newton(v,bound(j,e,c),(j,e,c)) for (j,c),v in vals.items())

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    parser=ArgumentParser()
    parser.add_argument("part",choices=["all","finite","even","odd"],nargs="?",default="all")
    parser.add_argument("--limit",type=int,default=480)
    parser.add_argument("--first",type=int,default=1)
    parser.add_argument("--classes",default=CLASSES)
    args=parser.parse_args()
    t0=monotonic()
    if args.part in ("finite","all"):
        finite(classes=args.classes)
    check_reversal()
    for e,name in enumerate(("even","odd")):
        if args.part not in (name,"all"):
            continue
        cnt=0
        for start in range(args.first,args.limit+1,24):
            stop=min(args.limit,start+23)
            cnt+=upper(start,stop,e,args.classes)
            print(name,stop,"Newton entries so far",cnt,"seconds",round(monotonic()-t0),flush=True)
    print("PASS",args)
