"""Exact scalar checks for Sharp logarithmic interpolation of the gamma function.

Python 3, standard library only. All enclosures use integers. Run without -O.
"""
from fractions import Fraction
from math import isqrt

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

S = 10**48


def up(a, b):
    assert b > 0
    return -((-a) // b)


class I:
    """Interval with endpoints lo/S, hi/S. No binary floating point."""
    def __init__(self, x, y=None):
        if y is not None:
            assert isinstance(x, int) and isinstance(y, int) and x <= y
            self.lo, self.hi = x, y
        elif isinstance(x, I):
            self.lo, self.hi = x.lo, x.hi
        else:
            assert isinstance(x, (int, Fraction, str))
            r = Fraction(x) * S
            self.lo = r.numerator // r.denominator
            self.hi = up(r.numerator, r.denominator)

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(self, y):
        y = I(y)
        return I(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-I(y))

    def __rsub__(self, y):
        return I(y) + (-self)

    def __mul__(self, y):
        y = I(y)
        p = [u*v for u in (self.lo, self.hi) for v in (y.lo, y.hi)]
        return I(min(p)//S, up(max(p), S))

    __rmul__ = __mul__

    def inv(self):
        assert self.lo > 0
        return I(S*S//self.hi, up(S*S, self.lo))

    def __truediv__(self, y):
        return self * I(y).inv()

    def __rtruediv__(self, y):
        return I(y) * self.inv()

    def __pow__(self, k):
        assert isinstance(k, int) and k >= 0
        r = I(1)
        for _ in range(k):
            r *= self
        return r

    def __lt__(self, y):
        return self.hi < I(y).lo

    def __gt__(self, y):
        return I(y).hi < self.lo

    def __repr__(self):
        return f"[{self.lo}, {self.hi}]/{S}"


def box(a, b):
    return I(I(a).lo, I(b).hi)


def sqrt(x):
    x = I(x)
    assert x.lo > 0
    return I(isqrt(x.lo*S), isqrt(x.hi*S)+1)


def log_unit(x):
    """Atanh series for 1 <= x <= 2, with a two-sided tail check."""
    z = (x-1)/(x+1)
    assert I('-.34') < z < I('.34')
    t = z*z
    r = I(0)
    for k in reversed(range(60)):
        r = 1/I(2*k+1) + t*r
    # 2*(.34)^121/(121*(1-.34^2)) < 10^-48.
    assert 2*Fraction(34,100)**121*S < 121*(1-Fraction(34,100)**2)
    return 2*z*r + I(-1, 1)


LOG2 = log_unit(I(2))


def log(x):
    x = I(x)
    assert x.lo > 0
    k = 0
    while x.lo < S:
        x = x*2
        k -= 1
    while x.lo >= 2*S:
        x = x/2
        k += 1
    return k*LOG2 + log_unit(x)


# B_2, ..., B_22. The last term bounds the remainder.
bern = [I(q) for q in ('1/6','-1/30','1/42','-1/30','5/66','-691/2730',
                        '7/6','-3617/510','43867/798','-174611/330','854513/138')]


def jets(x):
    """log Gamma less the common constant, digamma and trigamma."""
    x = I(x)
    assert x > 0
    z = x + 24
    iz = z.inv()
    lz = log(z)
    f = (z-I('1/2'))*lz-z
    g = lz-iz/2
    h = iz+iz**2/2
    for i, b in enumerate(bern, 1):
        j = 2*i
        if i == len(bern):
            b = b*box(0, 1)
        f += b*iz**(j-1)/(j*(j-1))
        g -= b*iz**j/j
        h += b*iz**(j+1)
    prod = I(1)
    for n in range(24):
        prod *= x+n
        g -= 1/(x+n)
        h += 1/(x+n)**2
    return f-log(prod), g, h


def phi(u, w):
    u, w = I(u), I(w)
    l, g, _ = jets(w+I('.5'))
    return 1/(8*w) + l - jets(u)[0] - (w+I('.5')-u)*log(u), g-log(u)-1/(8*w*w)


def Hfun(u):
    u = I(u)
    _, g, h = jets(u)
    return u*(1 + log(u)-g)-I('.5'), 2 + log(u)-g-u*h


def kernels(s):
    """Return -A'(s), B(s), B'(s), J(s)."""
    s = I(s)
    u = 1/sqrt(s)
    f, g, _ = jets(u)
    f1, g1, h1 = jets(u+I('.5'))
    a = u**3*(1/(8*u) - f - log(u)/2 + f1)
    ap = u/(2*s)*(3*a/u + u**3*(-1/(8*u*u)-g-1/(2*u)+g1))
    b = I('1/8') - u*u*(g1-log(u))
    bp = u/(2*s)*(2*u*(g1-log(u)) + u*u*(h1-1/u))
    return ap, b, bp, u*(Hfun(u)[0]-u)


def show(x, places=12):
    ten = 10**places
    a, b = x.lo*ten//S, up(x.hi*ten, S)
    def fmt(j):
        return ('-' if j < 0 else '') + str(abs(j)//ten)+'.'+str(abs(j)%ten).zfill(places)
    return '(' + fmt(a) + ', ' + fmt(b) + ')'

def G(w):
    p, q = phi(1, w)
    return 3*p + I(w)*q


def at_min(u, w):
    """Convexity gives a lower bound valid within distance one of w."""
    a, b = phi(u, w)
    return a + b*box(-1, 1)


def check():
    # Normalized minimum in the original range.
    wlo, whi = '1.076456409483596595', '1.076456409483596596'
    assert G(wlo) < 0 < G(whi)
    w = box(wlo, whi)
    value = phi(1, w)[0]*w**3
    print('w0 in', show(w, 18), 'minimum in', show(value, 17))
    assert I('.0010001676272585') < value < I('.0010001676272586')
    assert phi(1, 1)[0] > I('.004')

    # Scalar bounds for the two parameter ranges.
    table = {
        '1': (6794, 8852, 3891, 7721, 7722),
        '2': (4366, 9175, 2726, 7318, 7319),
        '3': (3174, 9414, 2096, 7009, 7010),
        '4': (2464, 9602, 1697, 6759, 6760),
    }
    for s, (a,b,c,d,e) in table.items():
        p, q, r, j = kernels(s)
        assert 10**7*p > a and 10**5*q < b and 10**6*r > c
        assert I(d) < 10**5*j < I(e)
        print('s =', s, 'bounds on -A-prime, B, B-prime and J passed')
    def upper(a, b, p, q, r, v, w):
        y = 1+b*w
        z = b*w/2
        return -p+q*(w/(1+a*w))**2 - v*r*(1-z)/(1+z)**5-v**3/(6*y*y)
    for a in (1,2,3):
        b = a+1
        p,q,r,v,_ = table[str(b)]
        w = table[str(a)][-1]
        bound = upper(a,b,I(p)/10**7,I(q)/10**5,I(r)/10**6,I(v)/10**5,I(w)/10**5)
        print('Q-prime on',a,b,'at a stationary point is below',show(bound,9))
        assert bound < 0
    bound = upper(0,1,I('.00067'),I('.09'),I('.0038'),I('.077'),I('1/12')) + I('.003003')/12
    print('Derivative bound for s <= 1', show(bound,9))
    assert bound < 0

    # The auxiliary function h-m on the small-u range.
    assert kernels('2.5')[1] > I('.093')
    assert Hfun('.5')[0] > I('.635')
    assert phi('.5','.632')[1] > 0
    assert I('.632')**2 * I('2.5') < 1
    assert Hfun('.25')[1] < I('.55')
    assert I('.10') < I('2.5')/(12*(1+I('7/40')*I('2.5'))**2)
    for a,b,c,d in [('.25','.375','5.5','.714'),('.375','.45','3.6','.773'),('.45','.5','2.9','.804')]:
        # m(a) > 1/sqrt(c). Use a lower exponential Taylor bound.
        assert phi(a,1/sqrt(c))[1] < 0
        assert Hfun(b)[1] < I(d)
        x = I('.093')*I(c)
        t, y = I(1), I(1)
        for k in range(1,7):
            t = t*x/k
            y += t
        assert y/(I('.9')+I(c)/4) > I(d)
        print(a,b,'h-prime <',d,'< m-prime')

    assert at_min('.5', '.63142') > I('.0007')
    # Bracket for the threshold. At the left endpoint use a witness.
    # At the right endpoint first enclose m in a short interval.
    a, b = '.43305100085', '.43305100087'
    y, z = I('.57548429110'), I('.57548429115')
    assert phi(a,'.57548429112')[0] < 0
    assert phi(b,y)[1] < 0 < phi(b,z)[1]
    p, d = phi(b,y)
    assert p + d*(z-y) > 0
    print('u-critical in', a, b)
    print('All rational enclosures passed.')


if __name__ == '__main__':
    check()
