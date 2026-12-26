"""Exact algebra checks for Sections 4--6 of Rigidity.tex.

Run with Python 3 and no third-party packages.  Polynomial equalities below
are identities in their indicated indeterminates, not sampled equalities.
The truncated-series and Section 6 loops are exact, but cover finite cases.
"""

from fractions import Fraction as F
from math import comb, factorial

if not __debug__:
    raise RuntimeError("Run without -O: the checks use assert statements")


class Poly:
    """Sparse polynomial over Q in a fixed number of indeterminates."""

    def __init__(self, n, terms=None):
        self.n = n
        self.terms = {tuple(e): F(c) for e, c in (terms or {}).items() if c}

    @classmethod
    def const(cls, n, c):
        return cls(n, {(0,) * n: F(c)})

    @classmethod
    def var(cls, n, i):
        e = [0] * n
        e[i] = 1
        return cls(n, {tuple(e): 1})

    def coerce(self, other):
        if isinstance(other, Poly):
            assert other.n == self.n
            return other
        return Poly.const(self.n, other)

    def __add__(self, other):
        other = self.coerce(other)
        out = dict(self.terms)
        for e, c in other.terms.items():
            out[e] = out.get(e, F(0)) + c
        return Poly(self.n, out)

    __radd__ = __add__

    def __neg__(self):
        return Poly(self.n, {e: -c for e, c in self.terms.items()})

    def __sub__(self, other):
        return self + -self.coerce(other)

    def __rsub__(self, other):
        return self.coerce(other) - self

    def __mul__(self, other):
        other = self.coerce(other)
        out = {}
        for e, c in self.terms.items():
            for f, v in other.terms.items():
                g = tuple(x + y for x, y in zip(e, f))
                out[g] = out.get(g, F(0)) + c * v
        return Poly(self.n, out)

    __rmul__ = __mul__

    def __truediv__(self, scalar):
        scalar = F(scalar)
        return Poly(self.n, {e: c / scalar for e, c in self.terms.items()})

    def __pow__(self, power):
        assert isinstance(power, int) and power >= 0
        out = Poly.const(self.n, 1)
        base = self
        while power:
            if power & 1:
                out *= base
            base *= base
            power >>= 1
        return out

    def __eq__(self, other):
        return self.terms == self.coerce(other).terms

    def derivative(self, variable):
        out = {}
        for powers, coefficient in self.terms.items():
            if powers[variable]:
                new = list(powers)
                new[variable] -= 1
                out[tuple(new)] = coefficient * powers[variable]
        return Poly(self.n, out)

    def coefficient(self, variable, power):
        """Coefficient in one indeterminate, still in the same ring."""
        out = {}
        for powers, coefficient in self.terms.items():
            if powers[variable] == power:
                new = list(powers)
                new[variable] = 0
                out[tuple(new)] = coefficient
        return Poly(self.n, out)

    def degree(self, variable):
        return max((p[variable] for p in self.terms), default=-1)


class Rat:
    """Unreduced rational function over the same polynomial ring."""

    def __init__(self, num, den=1):
        if not isinstance(num, Poly):
            assert isinstance(den, Poly)
            num = den.coerce(num)
        self.num = num
        self.den = num.coerce(den)
        assert self.den.terms

    def coerce(self, other):
        if isinstance(other, Rat):
            return other
        return Rat(self.num.coerce(other))

    def __add__(self, other):
        other = self.coerce(other)
        return Rat(self.num * other.den + other.num * self.den,
                   self.den * other.den)

    __radd__ = __add__

    def __neg__(self):
        return Rat(-self.num, self.den)

    def __sub__(self, other):
        return self + -self.coerce(other)

    def __rsub__(self, other):
        return self.coerce(other) - self

    def __mul__(self, other):
        other = self.coerce(other)
        return Rat(self.num * other.num, self.den * other.den)

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self.coerce(other)
        return Rat(self.num * other.den, self.den * other.num)

    def __eq__(self, other):
        other = self.coerce(other)
        return self.num * other.den == other.num * self.den


def rising(x, order):
    out = x.coerce(1)
    for j in range(order):
        out *= x + j
    return out


def moment_numerator(order):
    """(d)_order E[T^order], symbolically in (d,k)."""
    d, k = Poly.var(2, 0), Poly.var(2, 1)
    alpha = (d - 1 + k) / 2
    beta = (d - 1 - k) / 2
    out = Poly.const(2, 0)
    for i in range(order + 1):
        out += ((-1) ** (order - i) * comb(order, i)
                * rising(alpha, i) * rising(beta, order - i))
    return out


def check_universal_moments():
    """Coefficient comparison proves these identities for all d and k."""
    d, k = Poly.var(2, 0), Poly.var(2, 1)
    assert moment_numerator(2) == k**2 + d - 1
    assert moment_numerator(3) == k * (k**2 + 3*d - 1)
    assert moment_numerator(5) == k * (k**4 + (10*d+10)*k**2
                                        + 15*d**2 + 20*d - 11)
    # E[TV] = k/(d(d+1)); the mixed-moment numerator is alpha-beta.
    assert moment_numerator(1) == k
    # This is the only extra simplification in the h^6 coefficient.
    assert k**2 + d - 1 == (k**2 + 3*d - 1) - 2*(d+1) + 2
    print("SECTION 4: universal moment and coefficient identities PASS")


class Series:
    """Truncated h-series with polynomial coefficients."""

    def __init__(self, coeff):
        self.c = coeff
        self.N = len(coeff) - 1

    @classmethod
    def zero(cls, N, nvars):
        return cls([Poly.const(nvars, 0) for _ in range(N + 1)])

    @classmethod
    def one(cls, N, nvars):
        out = cls.zero(N, nvars)
        out.c[0] = Poly.const(nvars, 1)
        return out

    def __add__(self, other):
        return Series([a+b for a,b in zip(self.c, other.c)])

    def __sub__(self, other):
        return Series([a-b for a,b in zip(self.c, other.c)])

    def __mul__(self, other):
        out = Series.zero(self.N, self.c[0].n)
        for i, a in enumerate(self.c):
            for j, b in enumerate(other.c[:self.N-i+1]):
                out.c[i+j] += a*b
        return out

    def scale(self, scalar):
        return Series([p*scalar for p in self.c])

    def shift(self, order):
        out = Series.zero(self.N, self.c[0].n)
        for i in range(self.N-order+1):
            out.c[i+order] = self.c[i]
        return out

    def power(self, exponent):
        out = Series.one(self.N, self.c[0].n)
        for _ in range(exponent):
            out *= self
        return out

    def log(self):
        one = Series.one(self.N, self.c[0].n)
        delta = self - one
        assert not delta.c[0].terms
        out = Series.zero(self.N, self.c[0].n)
        power = one
        for j in range(1, self.N+1):
            power *= delta
            out += power.scale(F((-1)**(j+1), j))
        return out

    def atanh(self):
        assert not self.c[0].terms
        out = Series.zero(self.N, self.c[0].n)
        for j in range(1, self.N+1, 2):
            out += self.power(j).scale(F(1,j))
        return out


def rising_int(x, count):
    out = 1
    for j in range(count):
        out *= x+j
    return out


def dirichlet_moment(alpha, beta, power_t, power_v):
    """E[T^power_t V^power_v], T=right mass-left mass."""
    d = alpha + beta + 1
    numerator = sum((-1)**(power_t-i) * comb(power_t,i)
                    * rising_int(alpha,i) * rising_int(beta,power_t-i)
                    for i in range(power_t+1))
    return F(numerator * factorial(power_v), rising_int(d,power_t+power_v))


def formal_mean_coefficients(d, k):
    """Solve the exact residual as a formal h-series, independently of §4."""
    assert d >= 4 and 0 < k <= d-3 and (d-1-k)%2 == 0
    alpha, beta = (d-1+k)//2, (d-1-k)//2
    N, nv = 5, 4
    a2,a3,a4,a5 = [Poly.var(nv,i) for i in range(nv)]
    one = Series.one(N,nv)
    q = Series.zero(N,nv)
    q.c[2],q.c[3],q.c[4],q.c[5] = a2,a3,a4,a5
    density = one
    power = one
    exponent = F(-d,2)
    binomial = F(1)
    for j in range(1,N+1):
        power *= q
        binomial *= (exponent-j+1)/j
        density += power.scale(binomial)

    moments = {(j,l):dirichlet_moment(alpha,beta,j,l)
               for j in range(N+1) for l in range(N-j+1)}

    def expectation(sign, eta):
        out = Series.one(N,nv)
        for j in range(1,N+1):
            for l in range(j+1):
                coeff = comb(j,l) * sign**(j-l) * moments[j-l,l]
                out += eta.power(l).shift(j).scale(coeff * density.c[j])
        return out

    def residual(eta):
        return (expectation(1,eta).log()
                -expectation(-1,eta).log()
                -eta.atanh().scale(2*k))

    eta = Series.zero(N,nv)
    for j in range(1,N+1):
        eta.c[j] = residual(eta).c[j] / (2*k)
    assert all(not p.terms for p in residual(eta).c)
    A = F(k*k+3*d-1,(d+1)*(d+2))
    B = F(k**4+(10*d+10)*k*k+15*d*d+20*d-11,
          (d+1)*(d+2)*(d+3)*(d+4))
    C = (d+2)*(B-A*A)
    expected = Series.zero(N,nv)
    expected.c[3] = -A*a3/2
    expected.c[5] = -B*a5/2 + (C+2*A)*a2*a3/4
    assert all(x==y for x,y in zip(eta.c, expected.c)), (d,k)


def check_formal_series():
    cases = [(d,k) for d in range(4,14)
             for k in range(d-3,0,-2)]
    cases += [(17,8),(17,14),(31,2),(31,28)]
    for d,k in cases:
        formal_mean_coefficients(d,k)
    print(f"SECTION 4: exact formal h-series PASS ({len(cases)} finite pairs)")


def fixed_A_formulas():
    """Return rational functions B_j,C_j in indeterminates (j,A)."""
    j,A = Poly.var(2,0), Poly.var(2,1)
    t = A*(j+1)*(j+2)-3*j+1  # substituted k^2
    B = Rat(t*t+(10*j+10)*t+15*j*j+20*j-11,
            (j+1)*(j+2)*(j+3)*(j+4))
    C = (B-Rat(A*A))*(j+2)
    return j,A,B,C


def check_section_five():
    j,A,B,C = fixed_A_formulas()
    H=(j+3)*(j+4)*(j+5)
    X=(j+2)*A
    E=(j+3)*X-X*X-3*(j-1)
    U=6*(j-3)+8*(j+3)*A-(10*j+26)*A*A
    _,_,Bnext,Cnext = fixed_A_formulas()
    # Evaluation j -> j+1 is a polynomial substitution in both numerator
    # and denominator. It is implemented below without numerical sampling.
    def substitute_j(poly):
        out=Poly.const(2,0)
        for (ej,ea),coef in poly.terms.items():
            out += coef*(j+1)**ej*A**ea
        return out
    Bnext=Rat(substitute_j(Bnext.num),substitute_j(Bnext.den))
    Cnext=Rat(substitute_j(Cnext.num),substitute_j(Cnext.den))
    assert Rat((j+2)*H)*(B-Bnext)==Rat(4*E)
    assert Rat(H)*(Cnext-C)==Rat(U)
    # The claimed endpoint E values are rational identities in j.
    lowX=Rat(3*j,j+1)
    lowE=lowX*(j+3)-lowX*lowX-3*(j-1)
    assert lowE == Rat(12,j+1)-Rat(9,(j+1)**2)
    assert (j+3)*j-j*j-3*(j-1)==3
    print("SECTION 5: both adjacent-difference identities PASS in Q(j,A)")

    def coeff(d,k):
        AA=F(k*k+3*d-1,(d+1)*(d+2))
        BB=F(k**4+(10*d+10)*k*k+15*d*d+20*d-11,
             (d+1)*(d+2)*(d+3)*(d+4))
        CC=(d+2)*(BB-AA*AA)
        return AA,BB,CC
    a,b=coeff(7,2),coeff(17,8)
    assert a[0]==b[0]==F(1,3)
    assert a[1]>b[1] and b[2]-a[2]>F(2,5)*(a[1]-b[1])
    rho=(a[2]-b[2])/(2*(a[1]-b[1]))
    lam=-4-20*rho
    assert rho<F(-1,5) and lam>0
    print("SECTION 5: (7,2)/(17,8): A=1/3, rho=",rho,"lambda=",lam)


def check_section_six():
    """Formal recurrence checks; the loops do not prove the resultant step."""
    X,Y,U,d,v1,lam = [Poly.var(6,i) for i in range(6)]

    def derivation(poly):
        return (poly.derivative(0)*Y
                +poly.derivative(1)*(v1-lam*X*X/2)
                +poly.derivative(2)*(U*U+X))

    # The integrated cubic first integral is invariant under this derivation.
    invariant=Y*Y-(2*v1*X-lam*X**3/3)
    assert not derivation(invariant).terms

    P=Poly.const(6,1)
    a,b=Poly.const(6,1),Poly.const(6,0)
    for order in range(1,8):
        j=order-1
        P=derivation(P)-(d+2*j)*U*P
        next_a=-(d+j)*a
        next_b=j*a-(d+j+2)*b
        a,b=next_a,next_b
        assert P.degree(2)==order
        assert P.coefficient(2,order)==a
        if order>=2:
            assert P.coefficient(2,order-1)==0
            assert P.coefficient(2,order-2)==b*X
        Z=derivation(P)-order*U*P
        assert Z.degree(2)==order-1
        assert Z.coefficient(2,order-1)==(order*a-2*b)*X

    # At t=0, T_j = (s*z+z^2-1) d/dz - j*s.  All these
    # calculations are polynomial identities in (z,s,d), for each r.
    z,s,D0=[Poly.var(3,i) for i in range(3)]
    W=s*z+z*z-1

    def T(order,poly):
        return W*poly.derivative(0)-order*s*poly

    def mod_W(poly):
        """Euclidean remainder in z modulo the monic quadratic W."""
        out=poly
        while out.degree(0)>=2:
            highest=out.degree(0)
            lead=out.coefficient(0,highest)
            out=out-lead*z**(highest-2)*W
        return out

    for r in range(1,8):
        R=Poly.const(3,1)
        product=R
        aa,bb=Poly.const(3,1),Poly.const(3,0)
        for j in range(r):
            R=T(j,R)-(D0+2*j)*z*R
            product*= -j*s-(D0+2*j)*z
            aa,bb=-(D0+j)*aa, j*aa-(D0+j+2)*bb
        S0=T(r,R)-r*z*R
        assert S0.degree(0)==r-1
        assert S0.coefficient(0,r-1)==-(r*aa-2*bb)
        assert mod_W(S0 + r*(s+z)*product)==0
    print("SECTION 6: cubic invariant and recurrence identities PASS")
    print("SECTION 6: infinity-limit product identity PASS (r=1..7, finite)")


def main():
    check_universal_moments()
    check_formal_series()
    check_section_five()
    check_section_six()


if __name__ == "__main__":
    main()
