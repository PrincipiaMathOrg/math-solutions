"""Reproduce the exact finite examples in Cones.pdf. Python standard library.

Run python check_family.py. No floating point or third-party dependencies.
For general experiments use four_factors.py.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb
from four_factors import (FACTORS, algebraic_gap_zero, coefficients, degree,
                          expand, first_descent, generators, rational_gap, ray)
from check_growth import multiply, require


def rises(p):
    return all(p[i] <= p[i+1] for i in range(len(p)//2))


def census(D):
    hits = []
    seen = 0
    # Independent of the 36-term recurrence, increment the Phi_4 power by
    # direct convolution and test the full lists through the midpoint.
    for d in range(1, D//8+1):
        for c in range((D-8*d)//20+1):
            for b in range((D-8*d-20*c)//6+1):
                p = expand((0, b, c, d))
                for a in range((D-(len(p)-1))//2+1):
                    seen += 1
                    if rises(p):
                        hits.append((a, b, c, d))
                    p = (p[0], p[1])+tuple(x+y for x, y in zip(p, p[2:]))+p[-2:]
    print("Degree bound, tuples with d>0, unimodal:", D, seen, len(hits))
    return seen, hits


def basic():
    for x in product(range(5), repeat=4):
        a, b, c, d = x
        p = expand(x)
        require(len(p) == degree(x)+1 and p == p[::-1], "reciprocity", x)
        require(sum(p) == 2**a*3**b*5**c and sum(p[::2])-sum(p[1::2]) == 2**a,
                "evaluations", x)
        require((p+(0,)*4)[:4] == (1, d, a+comb(d, 2), b+a*d+comb(d, 3)-d),
                "prefix", x)
        require(tuple(coefficients(x)) == p[:len(p)//2+1], "recurrence", x)
        require((first_descent(x) is None) == rises(p), "membership", x)
    print("Full expansions and recurrence checks: 625")
    n, small = census(120)
    m, big = census(250)
    require((n, len(small), m, len(big)) == (6297, 664, 100329, 39214), "counts")
    require(all(2**a*(3**b*5**c-1) >= degree((a,b,c,d)) for a,b,c,d in big),
            "alternating sum")
    good = set(big)
    pairs = 0
    for i, x in enumerate(small):
        for y in small[i:]:
            z = tuple(u+v for u, v in zip(x, y))
            if degree(z) <= 250:
                pairs += 1
                require(z in good, "closure", x, y)
    require(pairs == 220780, "pair count")
    print("Unordered sums with repetition:", pairs)
    for x in ((7,4,1,1), (8,7,0,2), (30,0,4,2), (10,12,1,4), (9,9,2,4)):
        require(x in good and first_descent(x) is None, "seed", x)
    require(first_descent((6,4,1,1)) == (32,905,874), "left neighbor")
    require(first_descent((8,4,1,1)) == (34,3547,3492), "right neighbor")
    require(expand((0,0,4,2))[3] == -2, "quotient")


def rays():
    rows = {
        (7,4,1,1): ((0,), (1,)),
        (6,4,1,1): ((0,3), (2,3)),
        (2,2,1,1): ((0,5), (2,5)),
        (3,2,0,1): ((0,13,8,15,10,11), (6,8,10,11,13,15)),
        (1,1,1,1): ((0,7,8,9,10,11), (6,7,8,9,10,11)),
    }
    for x, (want, gens) in rows.items():
        least, failure = ray(x)
        require(failure is None and least == want and generators(least) == gens,
                "ray", x)
        # Direct powers independently check all gaps and the first cycle.
        p = expand(x)
        y = (1,)
        for k in range(1, max(least)+len(least)+2):
            y = multiply(y, p)
            require(rises(y) == (k >= least[k % len(least)]), "gaps", x, k)
        print("Ray", x, "least representatives", least, "generators", gens)
    for x in ((1,0,0,0), (0,0,0,1), (0,1,1,5)):
        least, failure = ray(x)
        require(least is None, "failed ray", x)
        if x[3]:
            _, r, t = failure
            require(0 < r <= 1 and -1 <= t < 1 and rational_gap(expand(x), r, t) <= 0,
                    "failed witness", x)
    # cos(2 pi/5) is the positive root of 4t^2+2t-1. For 1+z^5
    # this is a nontrivial point of equality at every radius.
    h = (-1, 2, 4)
    require(algebraic_gap_zero((1,0,0,0,0,1), h, (1,0), (0,Q(1,2))) is False,
            "not a fifth root")
    # Set t=u/2, so 4t^2+2t-1 = u^2+u-1.
    require(algebraic_gap_zero((1,0,0,0,0,1), (-1,1,1), (Q(1,2),0), (0,Q(1,2))),
            "algebraic equality")
    require(not algebraic_gap_zero((1,1), (-1,1,1), (1,0), (0,Q(1,2))),
            "no equality")



def differences(x, width=2):
    """Exact ratios to the middle binomial, without forming giant integers."""
    a,b,c,d = x
    h = expand((0,b,c,d))
    m = a + (len(h)-1)//2
    k0 = a//2
    def ratio(k):
        if k < 0 or k > a:
            return Q(0)
        k = min(k, a-k)
        v = Q(1)
        for t in range(k+1, k0+1):
            v *= Q(t, a-t+1)
        return v
    def value(j):
        return sum((u*ratio((j-i)//2) for i,u in enumerate(h)
                    if u and (j-i)%2 == 0), Q(0))
    return [value(m-r)-value(m-r-1) for r in range(width)]

def moments():
    def moment(p, z):
        mid = len(p)//2
        return Q(sum(u*z**j*(j-mid)**2 for j,u in enumerate(p)),
                 sum(u*z**j for j,u in enumerate(p)))
    var = [(moment(p, 1), moment(p, -1)) for p in FACTORS]
    require(var == [(1,1),(6,18),(50,150),(48,16)], "variances")
    print("Signed second moments:", var)
    count = 0
    for b,c,d in product(range(5), range(4), range(1,4)):
        w = multiply(expand((0,b,c,d)), (1,-1))
        for r in (Q(1,7), Q(2,5), Q(9,10)):
            def val(z):
                return sum(u*z**j for j,u in enumerate(w))
            def ratio(k):
                return (1+r**k)/(1-r**k)
            rhs = (ratio(1)**(d-1)*ratio(3)**(b-d)*ratio(5)**(c-d)*
                   ratio(9)**(-b)*ratio(25)**(-c)*ratio(15)**d)
            require(rhs == val(r)/val(-r), "radial identity", b, c, d, r)
            count += 1
    print("Exact rational radial checks:", count)


def central():
    count = 0
    for x in product(range(1,21), range(4), range(3), range(1,3)):
        p = expand(x)
        a = x[0]
        m = degree(x)//2
        for j, gap in enumerate(differences(x)):
            require(gap*comb(a,a//2) == p[m-j]-p[m-j-1], "central ratio", x, j)
        count += 1
    print("Binomial ratios versus polynomials:", count)
    cases = [((132795,12,0,1),1), ((132797,12,0,1),-7),
             ((398514,12,0,1),7), ((398516,12,0,1),-1),
             ((1195613,14,0,2),1), ((1195615,14,0,2),-7)]
    for x, target in cases:
        a,b,c,d = x
        j = 1-(a+b) % 2
        test = (2*j+1)*3**b*5**c-4*a-256*d-4
        require(test == target and differences(x)[j]*test > 0, "central sign", x)
        print("Central sign at", x, "agrees with", test)
    require(differences((238,5,1,1))[0] < 0, "finite exception")
    require(first_descent((100,0,5,1))[0] == 3, "low obstruction")
    tested = failed = 0
    for x in product(range(40,401,40), range(7), range(5), (1,2)):
        a,b,c,d = x
        if d == 1 and not b:
            continue
        k = 1-(a+b) % 2
        if (2*k+1)*3**b*5**c <= 4*a+256*d+4:
            continue
        tested += 1
        p = expand(x)
        m = len(p)//2
        bad = [i for i in range(1,m+1) if p[i] < p[i-1]]
        if bad:
            failed += 1
            require(bad == [m-k], "off-center exception", x)
    require((tested, failed) == (348,13), "finite exceptions", tested, failed)
    print("Favorable finite tests, exceptions:", tested, failed)


if __name__ == "__main__":
    basic()
    rays()
    moments()
    central()
