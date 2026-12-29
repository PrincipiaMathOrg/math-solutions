"""Exact census of unimodal products without prime-index factors.

A single integer test certifies all first differences of a product.
No libraries other than the Python standard library are needed.
"""
import argparse
from collections import Counter
from functools import lru_cache
from math import isqrt


def require(ok, context):
    if not ok:
        raise ArithmeticError(context)


def degree(n):
    e=k=n
    p=2
    while p*p<=k:
        if k%p==0:
            e-=e//p
            while k%p==0:
                k//=p
        p+=1
    return e-e//k if k>1 else e


def divisors(n):
    for a in range(1,isqrt(n)+1):
        if n%a==0:
            yield a
            if a*a!=n:
                yield n//a


def factors(D):
    """Evaluate at B. Extract the signed linear coefficient."""
    bits=D+3
    half=1<<(bits-1)
    mask=(1<<bits)-1

    @lru_cache(None)
    def value(n):
        v=(1<<(n*bits))-1
        for d in divisors(n):
            if d!=n:
                v,res=divmod(v,value(d))
                require(res==0,(n,d))
        return v

    rows=[]
    for n in range(4,2*D*D+1):
        d=degree(n)
        if d>D or d==n-1:
            continue
        v=value(n)
        linear=(((v>>bits)+half)&mask)-half
        require(v&mask==1 and abs(linear)<=1 and d%2==0,(n,d,linear))
        rows.append((linear,d,n,v))
    return rows


def expected(D,rows):
    """Independent multiset count by degree and linear coefficient."""
    dp=[Counter() for _ in range(D+1)]
    dp[0][0]=1
    for s,d,_,_ in rows:
        for total in range(d,D+1):
            for j,count in dp[total-d].items():
                dp[total][j+s]+=count
    raw=[sum(r.values()) for r in dp]
    pos=[sum(v for i,v in r.items() if i>0) for r in dp]
    return raw,pos


def enumerate_positive(D,rows):
    bits=D+3
    B=1<<bits
    # Offset the signed digits through the midpoint. No carry is possible.
    masks=[(B//2)*(((1<<(bits*(d//2+1)))-1)//(B-1)) for d in range(D+1)]
    groups={s:sorted((d,n,v) for u,d,n,v in rows if u==s) for s in (1,-1,0)}
    plus,minus,zero=(groups[s] for s in (1,-1,0))
    hits=[]
    seen=[0]*(D+1)
    path=[]

    def neutral(i,t,x):
        seen[t]+=1
        mask=masks[t]
        if (x+mask)&mask==mask:
            hits.append((t,tuple(sorted(path))))
        for k in range(i,len(zero)):
            d,n,v=zero[k]
            if t+d>D:
                break
            path.append(n)
            neutral(k,t+d,x*v)
            path.pop()

    def negative(i,t,x,j):
        neutral(0,t,x)
        if j<=1:
            return
        for k in range(i,len(minus)):
            d,n,v=minus[k]
            if t+d>D:
                break
            path.append(n)
            negative(k,t+d,x*v,j-1)
            path.pop()

    def positive(i,t,x,j):
        if j:
            negative(0,t,x,j)
        for k in range(i,len(plus)):
            d,n,v=plus[k]
            if t+d>D:
                break
            path.append(n)
            positive(k,t+d,x*v,j+1)
            path.pop()

    positive(0,0,1-B,0)
    return seen,sorted(hits)


def atoms_of(hits):
    # No divisor can introduce a prime index.
    members={path for _,path in hits}
    for d,path in hits:
        c=Counter(path)
        decomposable=False
        for e,a in hits:
            if 2*e>d:
                break
            v=Counter(a)
            if all(c[i]>=k for i,k in v.items()):
                b=tuple(sorted((c-v).elements()))
                if b in members:
                    decomposable=True
                    break
        if not decomposable:
            yield d,path


def display(path):
    return ' '.join(str(i)+('^'+str(m) if m>1 else '') for i,m in sorted(Counter(path).items()))


def census(D, verbose=False):
    if D<0:
        raise ValueError('nonnegative degree bound required')
    rows=factors(D)
    raw,pos=expected(D,rows)
    seen,hits=enumerate_positive(D,rows)
    require(seen==pos,'enumeration disagrees with bivariate counts')
    atoms=list(atoms_of(hits))
    print('factor count',len(rows))
    print('multisets including the empty one',sum(raw))
    print('multisets with positive linear coefficient',sum(pos))
    bydeg=Counter(d for d,_ in hits)
    byatom=Counter(d for d,_ in atoms)
    print('degree all positive-linear unimodal atoms')
    for d in range(2,D+1,2):
        if verbose or bydeg[d] or d==D:
            print(d,raw[d],pos[d],bydeg[d],byatom[d])
    print('least degree',min(bydeg,default=None))
    for d,a in atoms:
        if verbose or d==min(bydeg):
            print(d,display(a))
    if D>=60:
        prescribed={
            (4,)*5+(8,)+(9,)*3+(25,30),
            (4,)*4+(8,)*2+(9,)*2+(12,25,30),
            (4,)*3+(8,)*2+(9,)*3+(25,30)}
        require({path for d,path in hits if d<=60}==prescribed,'minimum census')
    if D>=66:
        require({d:bydeg[d] for d in range(60,67,2)}=={60:3,62:1,64:8,66:12},'through 66')
        require((66,(4,)*7+(9,)*4+(25,30)) in atoms,'Principia example')
    return hits,atoms


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('D',type=int,nargs='?',default=66)
    p.add_argument('--verbose',action='store_true')
    args=p.parse_args()
    census(args.D,args.verbose)
