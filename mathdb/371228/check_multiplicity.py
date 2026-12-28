"""Exact checks for the multiplicity formulas in Lengths.pdf.

Every floor, integration, comparison and radical enclosure uses integers
or fractions. No calls to the three-dimensional polytope program.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from argparse import ArgumentParser


def check(ok, data):
    if not ok:
        raise ArithmeticError(data)


def jumps(m):
    """Jumps of the quadratic coefficient of t P(M >= m), full lattice."""
    e = m % 2
    a, b = F(m-2+e, 4), F(m+e, 4)
    weights = (a, 1-e, 2*e-1-a, 1-2*e, 2*e-1-b, -e, b)
    return [(m+F(j-4, 2), w) for j, w in enumerate(weights)]


def probability(m, t):
    return sum(w*max(0, t-x)**2 for x, w in jumps(m))/t


def cubert_floor(a):
    lo, hi = 0, 1 << ((a.bit_length()+2)//3)
    while hi-lo > 1:
        v = (lo+hi)//2
        if v**3 <= a:
            lo = v
        else:
            hi = v
    check(lo**3 <= a < (lo+1)**3, ('cube root', a))
    return lo


def constant(m, digits=18):
    """Enclose the square-root coefficient C_m(1) by a decimal cell."""
    scale = 10**(digits+len(str(m))+6)
    lo = hi = F(0)
    for x, w in jumps(m):
        if x <= 0 or w == 0:
            continue
        a = cubert_floor(int(2*x)**2*scale**3)
        c = -F(9, 8)*w
        lo += min(a*c, (a+1)*c)/scale
        hi += max(a*c, (a+1)*c)/scale
    k = int(lo*10**digits)
    check(0 < lo <= hi < F(k+1, 10**digits), ('precision', m, lo, hi))
    return '%d.%0*d' % (k//10**digits, digits, k % 10**digits)


def probability_table(m, t):
    e, r = m % 2, t-m
    if r <= -2 or r >= 1:
        return int(r >= 1)

    def lower(p, x):
        return -x**3/4+p*x*x/4+(1-p)*max(F(0), x-F(1, 2))**2
    if r < -1:
        z = r+2
        return z*z/4+lower(e, z)/t
    if r < 0:
        z = r+1
        return F(1, 4)+z/2+(lower(e, z)+lower(1-e, 1-z))/t
    z = r
    return 1-(1-z)**2/4+lower(1-e, 1-z)/t


def sweep(t, q=1):
    """Integrate over u in [0,q] and w = v-u^2/(2t) mod 1.

    The endpoints where a floor changes are affine in u modulo one.
    Split only at their pairwise crossings and their crossings of zero.
    At fixed order, each interval length is affine and the multiplicity
    on each open interval is constant. Midpoint integration is exact.
    """
    pad = int(t)+2
    indices = list(range(-pad, q+pad+1))
    lines = [(F(a*a)/(2*t), -F(a)/t) for a in indices]
    cuts = {F(0), F(q)}
    for (a, b), (c, d) in combinations(lines, 2):
        start, slope = a-c, b-d
        left, right = sorted((start, start+q*slope))
        for j in range(left//1, right//1+1):
            u = (j-start)/slope
            if 0 < u < q:
                cuts.add(u)
    cuts = sorted(cuts)
    probs = defaultdict(F)
    for left, right in zip(cuts, cuts[1:]):
        u = (left+right)/2
        vals = [a+u*b for a, b in lines]
        heights = sorted({x % 1 for x in vals}|{F(0), F(1)})
        for low, high in zip(heights, heights[1:]):
            w = (low+high)/2
            floors = [(w-x)//1 for x in vals]
            counts = [0]*q
            for j in range(1, len(floors)):
                if floors[j] == floors[j-1]:
                    counts[indices[j] % q] += 1
            probs[tuple(counts)] += (right-left)*(high-low)/q
    check(sum(probs.values()) == 1, ('total', t, q))
    for s in range(q):
        check(sum(z*k[s] for k, z in probs.items()) == t/q, ('mean', t, q, s))
    return probs


def verify(full=False):
    for m in range(1, 201):
        e = m % 2
        moments = [0, -F(1, 2), m, 1-F(3*m, 2),
                   4*m-F(27, 8)+F(3*e, 4), -F(15*m, 2)+F(71, 8)-F(15*e, 8)]
        for i, mass in enumerate(moments):
            check(sum(w*(x-m)**i for x, w in jumps(m)) == mass, ('moment', i, m))
        for j in range(-28, 19):
            t = m+F(j, 12)
            if t > 0:
                p = probability(m, t)
                check(p == probability_table(m, t) and 0 <= p <= 1, ('piece', m, t))
    print('Multiplicity tables and six moments agree for m=1..200.')
    print('m    C_m(1) lies between this number and this number plus 10^(-18)')
    for m in [*range(1, 11), 100, 1000, 10000]:
        print(m, constant(m))
    vals = {F(j, 4) for j in range(1, 29)}
    vals.update([F(1, 9), F(2, 3), F(13, 5), F(117, 32), F(17, 3)])
    if full:
        vals.update([F(j, 3) for j in range(1, 49)])
    for t in sorted(vals):
        e = sweep(t)
        for m in range(1, 2*int(t)+5):
            p = sum(weight for (k,), weight in e.items() if k >= m)
            check(p == probability(m, t), ('sweep', m, t, p, probability(m, t)))
    print(len(vals), 'exact full-lattice sweeps agree with the seven weights.')
    for t in (F(1, 3), F(1), F(3, 2), F(11, 4), F(4), F(5), F(8)):
        e = sweep(t, 2)
        check(all(e.get((b, a)) == w for (a, b), w in e.items()), ('swap', t))
        for m in range(1, 2*int(t)+5):
            p = sum(w for (a, b), w in e.items() if a+b >= m)
            check(p == probability(m, t), ('parities', m, t))
    print('Seven exact two-parity sweeps agree after summation.')


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--full', action='store_true')
    parser.add_argument('--constant', type=int)
    args = parser.parse_args()
    if args.constant is not None:
        if args.constant < 1:
            parser.error('positive multiplicity required')
        print(constant(args.constant), '<= C_m(1) < this value + 10^(-18)')
    else:
        verify(args.full)
