"""Cross terms for all three pairs at the maximum active degree."""
from argparse import ArgumentParser
from time import monotonic
from edges import (M0, advance, begin, extract, newton, offset, ordinary,
                   reversed_rows)

PAIR_LIST = ("TQ","TC","QC")

def mixed(u,v,k,d):
    return 2*(k+3)*(d-k)*u[1]*v[1]-(k+4)*(d-k+1)*(u[0]*v[2]+u[2]*v[0])

def finite_pairs(kmax=320,m0=M0):
    b,q=[2],[0,1]
    vals={(c,e,k):[] for c in PAIR_LIST for e in (0,1) for k in range(1,kmax+1)}
    count=zeros=0
    for m in range(m0+1):
        n,e=divmod(m,2)
        polys={c:ordinary(b,q,c)+[0] for c in "TQC"}
        for pair in PAIR_LIST:
            u,v=[polys[c] for c in pair]
            d=max(len(u),len(v))-2
            for k in range(1,d):
                a=mixed(u[k-1:k+2],v[k-1:k+2],k,d)
                assert a>=0,(m,pair,k,a)
                count+=1
                zeros+=a==0
                if k<=kmax and begin(k)<=n<=begin(k)+2*k+2:
                    vals[pair,e,k].append(a)
        b,q=advance(b,q)
    print("Rows 0..%s:"%m0,count,"mixed inequalities; zeros:",zeros,flush=True)
    total=0
    for label,seq in vals.items():
        total+=newton(seq,2*label[2]+1,label)
    print("Low mixed Newton coefficients",total,flush=True)

def top_pairs(start,end,e):
    vals={(j,c):[] for j in range(start,end+1) for c in PAIR_LIST}
    for n,p,q in reversed_rows(begin(end)+4*end+8,end+3,e):
        if n<begin(start):continue
        for pair in PAIR_LIST:
            d0=max(offset(e,c) for c in pair)
            d=3*n+d0
            arr=[]
            for c in pair:
                shift=d0-offset(e,c)
                arr.append([extract(p,q,e,c,j-shift) if j>=shift else 0 for j in range(start-1,end+2)])
            for j in range(start,end+1):
                if begin(j)<=n<=begin(j)+4*j+8:
                    # Simultaneous reversal preserves the mixed determinant.
                    t=j-start
                    vals[j,pair].append(mixed(arr[0][t:t+3],arr[1][t:t+3],d-j,d))
    return sum(newton(v,4*j+7,(j,e,c)) for (j,c),v in vals.items())

if __name__=="__main__":
    if not __debug__:raise SystemExit("Run without -O.")
    parser=ArgumentParser()
    parser.add_argument("part",choices=["all","finite","even","odd"],nargs="?",default="all")
    args=parser.parse_args()
    t0=monotonic()
    if args.part in ("finite","all"):finite_pairs()
    for e,name in enumerate(("even","odd")):
        if args.part not in (name,"all"):continue
        total=0
        for start in range(1,481,24):
            total+=top_pairs(start,start+23,e)
            print(name,start+23,"mixed entries",total,"seconds",round(monotonic()-t0),flush=True)
    print("PASS",args)
