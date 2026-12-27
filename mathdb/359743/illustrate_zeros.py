"""Floating-point examples for Zeros.tex. No asymptotic assertion is tested.

The cost column describes the specified equal-mass cell coupling. It is
not the output of an optimal-transport solver. Python 3.10+ standard library.
"""
import cmath
import math
from math import cos, sin, tan, pi, log, sqrt, fsum


def angle_root(m, j):
    if not 1 <= j <= m-2:
        raise ValueError("index out of range")
    if 2*j > m-1:
        return pi-angle_root(m, m-1-j).conjugate()
    sign = (-1)**j
    a = (j+0.5)*pi
    t = complex(a, log(2*m*sin(a/m)))
    for _ in range(20):
        step = (cmath.sin(t)-sign*m*cmath.sin(t/m))/(cmath.cos(t)-sign*cmath.cos(t/m))
        t -= step
        if abs(step) < 2e-15*max(1, abs(t)):
            break
    error = abs(cmath.sin(t)/(m*cmath.sin(t/m))-sign)
    if not (j*pi < t.real < (j+1)*pi and t.imag > 0 and error < 5e-10):
        raise ArithmeticError((m, j, t, error))
    return t/m


def chord(z, real):
    return abs(z-real)/sqrt((1+abs(z)**2)*(1+real*real))


def mean(f, k):
    return fsum(f((j+0.5)*pi/k) for j in range(k))/k


def costs(m, steps):
    """Analytic projection bound and midpoint quadrature for the trial coupling."""
    vertical = []
    trial = []
    moments = []
    for j in range(1, m-1):
        z = angle_root(m, j)
        x = -cmath.tan(z/2)**2
        if j == 1:
            extreme = -m*m*x.real
        moments.append(1/sqrt(abs(x)))
        w = cmath.cos(z)
        # Stable form of the smaller eigenvalue from Section 5.
        norm = abs(w.imag)/(1+abs(w)**2)
        vertical.append(m*norm*sqrt(2/(1+sqrt(1-4*norm*norm))))
        t = (j-1)*pi/(m-2)
        step = pi/(steps*(m-2))
        trial.append(m*fsum(chord(w, cos(t+(k+0.5)*step)) for k in range(steps))/steps)
    return extreme, fsum(moments)/(m-2), fsum(vertical)/(m-2), fsum(trial)/(m-2)


def main():
    def g(a):
        return sin(a)/(1+cos(a)**2)

    def shift(a):
        return g(a)*((2*a-pi)**2+pi*pi/12)

    coefficient = mean(shift, 100000)/2
    print("Floating point only. Trial is a cell cost, not the optimum.")
    print("m   -m^2 Re x1    M(1/2)    m projection  m trial     log m times scaled difference")
    for m in (10, 30, 100, 300, 1000, 3000, 10000):
        extreme, moment, vertical, trial = costs(m, 64)
        print(f"{m:5d}  {extreme:.9f}  {moment:.6f}    {vertical:.6f}    {trial:.6f}"
              f"     {log(m)*(trial-vertical):.6f}")
    print(f"Predicted scaled difference limit: {coefficient:.6f}")


if __name__ == "__main__":
    main()
