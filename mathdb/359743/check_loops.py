"""Numerical illustration of the shrinking loop for n=3, type 2.

Use Python 3.10+ and the standard library. This program integrates the
explicit parameterization at finite levels. It does not verify a limit.
"""
import cmath
import math
from fractions import Fraction as F


def image(level, angle):
    """Upper arc on 0 <= angle <= 2*pi, for level > 1."""
    z = level*cmath.exp(1j*angle)
    root = cmath.sqrt(1+z)
    if root.imag < 0:
        root = -root
    return (z-1)/root


def area(tau, steps):
    nlevel = 3*math.exp(-tau)
    if not 1 < nlevel < 3:
        raise ValueError("need 1 < N < 3")
    start = math.acos((3-nlevel*nlevel)/(2*nlevel))
    height = math.sqrt(nlevel*nlevel-1)
    left = image(nlevel, start)
    right = image(nlevel, 2*math.pi-start)
    if max(abs(z-1j*height) for z in (left, right)) > 1e-11:
        raise ArithmeticError("crossing endpoints")
    # Translate the origin to the crossing to avoid cancellation.
    def point(k):
        return image(nlevel, start+2*(math.pi-start)*k/steps) - 1j*height

    points = [0j]+[point(k) for k in range(1, steps)]+[0j]
    return abs(math.fsum((z.conjugate()*w).imag for z, w in zip(points, points[1:])))/2


if __name__ == "__main__":
    if F(16, 15)*F(81, 128)*8 != F(27, 5):
        raise ArithmeticError("area constant")
    print("n=3 type 2: floating-point loop areas for N=3 exp(-tau)")
    print("tau       area             area/tau^(5/2)   refinement change")
    for t in (0.1, 0.03, 0.01, 0.003, 0.001, 0.0003):
        a1 = area(t, 8192)
        a2 = area(t, 16384)
        print(f"{t:7.4f}  {a2:.8e}   {a2/t**2.5:10.6f}       {abs(a2/a1-1):.2e}")
    print("Predicted limiting ratio 27/5 = 5.4")
