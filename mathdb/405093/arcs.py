"""Rational upper and lower bounds for the angular integrals in Task 2."""
from fractions import Fraction as F


def exp_minus_upper(t):
    # Invert the positive Taylor sum. All inputs are nonnegative.
    s = term = F(1)
    for k in range(1, 81):
        term *= F(t, k)
        s += term
    return 1/s


def exp_upper(t):
    # -log(1-x) >= x on [0,1).
    assert 0 <= t < 32
    return (1-t/32)**(-32)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O.")
    V = 160
    m = 2*V
    pi = F(22, 7)
    sqrtV = F(127, 10)
    sqrtmp = F(18)
    assert sqrtV**2 > V and sqrtmp**2 > m+2
    # Tilt and phase constants.
    assert exp_upper(F(4, 15))*F(8, 7) < F(8, 5)
    assert 4*(1+4*F(16, 15)**2) < 25
    # Central Gaussian integral, in units of sqrt(pi/2).
    b = F(47, 48)**2 * F(15, 16)**3
    loss = 3*exp_minus_upper(F(V, 16))
    assert b > (F(88, 100)+loss)**2
    x = F(48, 47)
    c = F(4, 5*V)*(75*x**2+30*x**3+F(21, 5)*x**4)
    assert c**2*x < F(59, 100)**2
    # The estimates decrease from these left endpoints.
    middle = 16*pi*V*sqrtV*exp_minus_upper(F((V-10)*47, 384))
    assert middle < F(2, 1000)
    assert (F(25, 16)*exp_upper(F(1, 10)))**5 < min(F(3, 2)**8, F(2)**4)
    bad = 64*(m+2)*sqrtmp*exp_minus_upper(F(m, 10))
    outer = 4*pi*V*sqrtV*(exp_minus_upper(F(3*V, 40))+bad)
    assert outer < F(16, 100)
    assert F(88-59, 100) - F(2, 1000) - F(16, 100) > 0
    print('Angular estimates verified by rational bounds from V=160 and m=320.')
    print('Scaled integral lower bound: 0.29 - 0.002 - 0.16 = 0.128.')


if __name__ == '__main__':
    main()
