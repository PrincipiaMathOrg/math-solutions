"""Independent checks of the rational Hermite-mean algorithm. Run with Python 3."""
from fractions import Fraction as F
from math import comb
from random import Random
from hermite_mean import enclose, lower_power, moments

if not __debug__:
    raise RuntimeError('Enable assertions to run the checks')


def dd(nodes, p):
    """Confluent divided difference of x**p for integer p, using a full table."""
    xs = sorted(nodes)
    row = [x**p for x in xs]
    factor = F(1)
    for j in range(1, len(xs)):
        factor = factor*(p-j+1)/j
        row = [(row[i+1]-row[i])/(xs[i+j]-xs[i]) if xs[i+j] != xs[i]
               else factor*xs[i]**(p-j) for i in range(len(xs)-j)]
    return row[0]


def sign_test(a, b, i, j, p, x):
    dp = dd([a]*(i+1)+[b]*(j+1)+[x], p)
    dq = dd([a]*(j+1)+[b]*(i+1)+[x], p)
    assert dp*dq > 0
    return abs(dp)*(x-a)**(i-j)-abs(dq)*(b-x)**(i-j)


def direct_moment(nodes, q, degree):
    """Truncated generalized binomial expansion by a product of geometric series."""
    h = [F(1)]+[F(0)]*degree
    for x in nodes:
        updated = []
        for j in range(degree+1):
            updated.append(sum(h[j-i]*x**i for i in range(j+1)))
        h = updated
    value, b = F(1), F(1)
    for j in range(1, degree+1):
        b = b*(q-j+1)/j
        value += b*h[j]/comb(len(nodes)+j-1,j)
    return value


def check():
    rng = Random(316887)
    for _ in range(300):
        k = rng.randrange(1, 301)
        x = F(rng.randrange(10001),10000)
        bits = rng.randrange(1,70)
        estimate = lower_power(x,k,bits)
        assert 0 <= x**k-estimate <= F(2*k,2**bits)
    print('300 dyadic power error bounds passed')
    for _ in range(72):
        a, b = rng.randrange(1,8), rng.randrange(1,8)
        tau = F(rng.randrange(1,8),9)
        t = F(rng.randrange(18),17)
        q = F(rng.randrange(-11,9),3)
        u, v = moments(a,b,tau,q,10)(t)
        x = (2*t-1)*tau
        assert u == direct_moment([tau]*a+[-tau]*b+[x],q,10)
        assert v == direct_moment([tau]*b+[-tau]*a+[x],q,10)
    print('144 direct series comparisons passed')
    cases = 0
    for a,b in [(F(1),F(2)),(F(5,4),F(3,2))]:
        for i,j in [(1,0),(2,0),(2,1),(4,0),(5,1),(7,6),(11,0)]:
            for p in [-1,-2,-3,-6,i+j+2,i+j+4]:
                left,right = enclose(a,b,i,j,p,'1e-7')
                assert sign_test(a,b,i,j,p,left) <= 0
                assert sign_test(a,b,i,j,p,right) >= 0
                cases += 1
    print(cases,'brackets verified by direct confluent divided differences')
    anchors = 0
    for i,j in [(1,0),(2,0),(4,1),(5,3),(6,1),(9,8)]:
        n = i+j+1
        for p,exact in ((-1,F(8,5)),(F(n,2),F(2)),(n+1,F(5,2))):
            lo,hi = enclose(1,4,i,j,p,'1e-6')
            assert lo <= exact <= hi
            anchors += 1
    print(anchors,'harmonic, geometric and arithmetic anchors passed')
    for i,j,p in [(10**100,0,0),(10**100,10**100-1,'-2'),(10**6,0,'1/3')]:
        stats = {}
        lo,hi = enclose(1,2,i,j,p,'1e-10',stats=stats)
        assert 1 < lo <= hi < 2 and hi-lo <= F('1e-10')
        if F(p) > -1:
            assert hi > F(4,3)
        else:
            assert lo < F(4,3)
        print('digits in m1',len(str(i)),'gap digits',len(str(i-j)),
              'p',p,'range',lo,hi,stats)
    print('All certified-mean checks passed.')


if __name__ == '__main__':
    check()
