"""Exact checks for Quadratic Bernoulli sums. Python 3.10+, standard library.

The default evaluates all moduli to 768 and all orders from 1 to 8.
The --figure option prints the analytic curves in the paper.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import cache
from math import comb, exp, gcd, isqrt, prod


def require(condition, description):
    if not condition:
        raise ArithmeticError(description)


@cache
def factor(n):
    if n < 1:
        raise ValueError(n)
    result = []
    p = 2
    while p*p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            result.append((p, e))
        p = 3 if p == 2 else p + 2
    if n > 1:
        result.append((n, 1))
    return tuple(result)


def divisors(n):
    ds = [1]
    for p, e in factor(n):
        ds = [d*p**j for d in ds for j in range(e+1)]
    return ds


def character(D, n):
    """Kronecker symbol (D/n) for positive n, one prime at a time."""
    value = 1
    for p, e in factor(n):
        if D % p == 0:
            return 0
        if e % 2:
            if p == 2:
                value *= 1 if D % 8 in (1, 7) else -1
            else:
                value *= 1 if pow(D, (p-1)//2, p) == 1 else -1
    return value


def fundamental(D):
    """Write D = d f^2 with d fundamental, allowing d=1."""
    if D == 0 or D % 4 not in (0, 1):
        raise ValueError(D)
    b = (1 if D > 0 else -1)*prod(p for p, e in factor(abs(D)) if e % 2)
    d = b if b % 4 == 1 else 4*b
    f = isqrt(D//d)
    require(d*f*f == D, ("conductor", D, d, f))
    return d, f


@cache
def bernoulli(j):
    if j == 0:
        return Q(1)
    return -sum(comb(j+1, k)*bernoulli(k) for k in range(j))/(j+1)


def moments(weights, n, order):
    """All Bernoulli sums for an integer-weighted list of grid numerators."""
    S = [0]*(order+1)
    for y, w in weights:
        x = w
        for j in range(order+1):
            S[j] += x
            x *= y
    R = [Q(s, n**j) for j, s in enumerate(S)]
    B = [sum(comb(r, j)*bernoulli(r-j)*R[j] for j in range(r+1))
         for r in range(order+1)]
    return R, B


@cache
def primitive(d, order):
    t = abs(d)
    return moments(((x, character(d, x)) for x in range(1, t+1)), t, order)[1]


@cache
def lifted(D, order):
    d, f = fundamental(D)
    B = primitive(d, order)
    return [f*B[r]*prod(1-Q(character(d, p), p**r) for p, _ in factor(f))
            for r in range(order+1)]


def root_profile(n):
    """Number of k mod n with {k^2/n}=u/D, for each reduced fraction."""
    table = [0]*n
    for D in divisors(n):
        q = n//D
        if any(e % 2 and D % p == 0 for p, e in factor(q)):
            continue
        copies = prod(p**(e//2) for p, e in factor(q))
        unit = prod(p**e for p, e in factor(q) if D % p)
        for u in range(D):
            if gcd(u, D) != 1:
                continue
            m = copies
            for p, e in factor(D):
                v = u*unit
                if p != 2:
                    m *= 1 + character(v, p)
                elif e == 2:
                    m *= 2 if v % 4 == 1 else 0
                elif e >= 3:
                    m *= 4 if v % 8 == 1 else 0
            table[u*q] = m
    return table


def check(bound, order):
    require(bound >= 1 and order >= 2, "use bound >= 1 and order >= 2")
    zero_count = 0
    for n in range(1, bound+1):
        direct = [0]*n
        for k in range(n):
            direct[k*k % n] += 1
        require(direct == root_profile(n), ("root table", n))
        R, B = moments(enumerate(direct), n, order)
        d = prod(p**(e//2) for p, e in factor(n))
        require(direct[0] == d, ("zero", n))
        for r in range(1, order+1):
            s = (-1)**r
            rhs = sum(lifted(s*c, order)[r]/(n//c)**(r-1)
                      for c in divisors(n) if s*c % 4 in (0, 1))
            if r == 1:
                rhs -= Q(d, 2)
            require(B[r] == rhs, ("lift", n, r, B[r], rhs))
            back = sum(comb(r+1, j)*B[j] for j in range(r+1))/(r+1)
            require(back == R[r], ("raw moment", n, r))
            if r > 1:
                possible = (r % 2 == 0 or n % 4 == 0 or
                            any(p % 4 == 3 for p, _ in factor(n)))
                sign = (-1)**(r//2+1)
                require((sign*B[r] > 0 if possible else B[r] == 0),
                        ("sign", n, r, B[r]))
                zero_count += int(B[r] == 0)
        if n in (1, 2, 3, 4, 5, 12, 15, 60, 120, 360, 720):
            print("N =", n, "  B sums:", ", ".join(map(str, B[1:5])))
    print(f"Exact root tables for 1..{bound} ({bound*(bound+1)//2} multiplicities)")
    print(f"{bound*order} exact conductor identities and raw moment conversions")
    print(f"{(order-1)*bound} sign tests for r >= 2, including {zero_count} zeros")
    print("Finite checks passed")


def path(points, style):
    cells = ["(%.6f,%.6f)" % xy for xy in points]
    return (r"\draw[%s] plot coordinates {" % style + "\n" +
            "\n".join(" ".join(cells[j:j+4]) for j in range(0, len(cells), 4))
            + "\n};")


def figure():
    """Upper-tail exponent and limiting inclusion profile for order two."""
    print(r"""\begin{center}
\begin{tikzpicture}[font=\sffamily\small]
\begin{scope}[x=2.95cm,y=3.65cm]
\node[anchor=west,text=navy,font=\sffamily\bfseries\small] at (0,1.22) {Logarithmic count};
\foreach \y in {0,0.5,1}{
 \draw[navy!18] (0,\y)--(2,\y);
 \node[left,navy] at (0,\y) {$\y$};
}
\foreach \x in {0,0.5,1,1.5,2}{
 \node[below,navy] at (\x,0) {$\x$};
}
\draw[navy!55,dashed] (1,0)--(1,1);
\node[below,text=navy] at (1,-.135) {$\tau/C$};""")
    print(path([((i/96)**2, 2*i/96-(i/96)**2) for i in range(97)]
               + [(2, 1)], "teal,line width=1.15pt"))
    print(r"""\fill[teal] (1,1) circle (2pt);
\node[below right,text=teal] at (1.11,.97) {$\Lambda(\tau)/C$};
\end{scope}
\begin{scope}[xshift=8cm,x=0.99cm,y=3.65cm]
\node[anchor=west,text=navy,font=\sffamily\bfseries\small] at (0,1.22) {Prime inclusion};
\foreach \y in {0,0.5,1}{
 \draw[navy!18] (0,\y)--(6,\y);
 \node[left,navy] at (0,\y) {$\y$};
}
\foreach \x/\m in {0/-3,1/-2,2/-1,3/0,4/1,5/2,6/3}{
 \node[below,navy] at (\x,0) {$\m$};
}
\draw[navy!30,dashed] (3,0)--(3,1);
\node[below,text=navy] at (3,-.135) {$t=(p/y-1)\log y$};""")
    for c, style in [(1, "teal,line width=1.08pt"),
                     (2, "navy,line width=.95pt,dashed")]:
        print(path([(3+i/24, 1/(1+exp(1.5*c*i/24)))
                    for i in range(-72, 73)], style))
    print(r"""\node[teal] at (4.8,.67) {$\tau\ge C$};
\node[navy] at (1.26,.36) {$\tau=C/4$};
\end{scope}
\end{tikzpicture}
\end{center}""")


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--bound", type=int, default=768)
    ap.add_argument("--order", type=int, default=8)
    ap.add_argument("--figure", action="store_true")
    args = ap.parse_args()
    if args.figure:
        figure()
    else:
        check(args.bound, args.order)
