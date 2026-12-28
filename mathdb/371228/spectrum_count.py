"""Count distinct positive maximal run lengths for both level parities.

Each missing level is counted in its own subsequence of step two.
The first two returned counts refer to missing even and missing odd
levels. The third combines multiplicities from both sides first.
Only lengths of multiplicity at least the prescribed minimum are counted.
The display ratios are floating point. All counts are exact.
"""
from math import isqrt
from collections import Counter
from argparse import ArgumentParser
from itertools import groupby


def icbrt(n):
    lo,hi=0,1<<((n.bit_length()+2)//3)
    while hi>lo+1:
        m=(hi+lo)//2
        if m**3<=n:
            lo=m
        else:
            hi=m
    return lo


def jcut(n,h):
    if h*h>n:
        return 0
    return (n+h*h)**2//(4*n*h*h)


def counts(n, minimum=1):
    if not isinstance(n,int) or n<1:
        raise ValueError('n must be a positive integer')
    if not isinstance(minimum,int) or minimum<1:
        raise ValueError('minimum must be a positive integer')
    low=max(1,icbrt(n//(2*minimum+3)**2))
    # All k in [2,low] occur in both parities by the flat-flank lemma.
    # Each k > 1 + cbrt(n) occurs at most once in the combined list.
    high=1+icbrt(n)
    flags=[bytearray(high+1) for _ in range(2)] if minimum<=255 else [[0]*(high+1) for _ in range(2)]
    c=[low-1]*3
    prev=0
    for j in range(1,jcut(n,low)+1):
        b=isqrt(j*n)
        k=b-prev
        prev=b
        if k<=low:
            continue
        s=(n+j+1)%2
        if k>high:
            if minimum==1:
                c[s]+=1
                c[2]+=1
        elif flags[s][k] < minimum:
            flags[s][k]+=1
            if flags[s][k]==minimum:
                c[s]+=1
            if flags[0][k]+flags[1][k]==minimum:
                c[2]+=1
    return tuple(c)


def brute(n, minimum=1):
    a=[isqrt(j*n) for j in range(n+1)]
    lengths=[]
    for j in (2,1):
        mask=(a[i]==a[i-1] for i in range(j,n+1,2))
        lengths.append(Counter(sum(1 for _ in g) for b,g in groupby(mask) if b))
    return tuple(sum(t>=minimum for t in counter.values())
                 for counter in (*lengths,lengths[0]+lengths[1]))


def sample():
    for n in (10**9-1,10**9,10**12+1,10**15-1,10**18+1,10**18):
        c=counts(n)
        print(n,*c,*(f'{k/(n**(1/3)):.8f}' for k in c),flush=True)


if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('--count',nargs=2,type=int,metavar=('N','MINIMUM'))
    args=parser.parse_args()
    if args.count:
        print(*counts(*args.count))
    else:
        for minimum,limit in ((1,3000),(2,1000),(3,1000),(5,1000),(256,300)):
            for n in range(1,limit+1):
                a,b=counts(n,minimum),brute(n,minimum)
                if a!=b:
                    raise ArithmeticError((n,minimum,a,b))
            print('Checked minimum',minimum,'for n up to',limit,flush=True)
        print('n  even  odd  union  (the same divided by the cube root of n)')
        sample()
        for m in (2,3,5,10):
            print('10^12+1, minimum',m,*counts(10**12+1,m))
