"""Rational bounds for the constants in Sections 6--8.

All assertions use integer powers and fractions. Printed decimals are
only for display.
"""
from fractions import Fraction as Q

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def exp_bounds(x, count=180):
    """Lower/upper rational bounds for exp(x), x>=0.

    After degree count the ratios of successive positive terms are at most
    x/(count+2).  Sum the resulting geometric majorant for the tail.
    """
    assert x >= 0 and x < count + 2
    term = Q(1)
    low = term
    for k in range(1, count + 1):
        term *= x / k
        low += term
    first = term * x / (count + 1)
    high = low + first / (1 - x / (count + 2))
    return low, high


def exp_minus_upper(x):
    return 1 / exp_bounds(x)[0]


def positive_integral_lower(power, endpoint, cells):
    """Lower bound for (1/2) integral_0^A x^power e^x/(1+e^x)^2 dx.

    Use the left endpoint for x^power and the right endpoint for the
    decreasing function e^x/(1+e^x)^2.  Replace exp at the right endpoint
    by its rational upper bound, preserving a lower bound for that factor.
    """
    h = Q(endpoint, cells)
    total = Q(0)
    # Round each positive cell contribution down to a common grid; this
    # avoids denominator explosion and remains a rational lower bound.
    scale = 10**18
    for i in range(cells):
        x = i * h
        right = (i + 1) * h
        eu = exp_bounds(right, 40)[1]
        cell = h * x**power * eu / (2 * (1 + eu)**2)
        total += Q(cell.numerator * scale // cell.denominator, scale)
    return total


integral_targets = [(2, 2, 200, Q(1969, 10000)),
                    (2, 3, 200, Q(408, 1000)),
                    (2, 4, 400, Q(5824, 10000)),
                    (4, 2, 100, Q(415, 1000))]
for power, endpoint, cells, target in integral_targets:
    value = positive_integral_lower(power, endpoint, cells)
    assert value > target
    print('integral', power, endpoint, cells, float(value), '>', float(target))

assert exp_bounds(Q(13, 10))[0] > Q(10, 3)
assert exp_bounds(Q(1))[0] > Q(27, 10)
e2upper = exp_bounds(Q(2))[1]
assert e2upper / (1 + e2upper)**2 > Q(104, 1000)
for y, target in [(Q(1), Q(76, 100)), (Q(3, 2), Q(9, 10)),
                  (Q(2), Q(96, 100))]:
    e = exp_bounds(2*y)[0]
    assert (e-1)/(e+1) > target

tbar = Q(9, 6250)
assert Q(414, 1000) / 200000 < tbar*tbar
# The bootstrap uses t<=1/sqrt(200000)<1/447, pi<22/7, and max x/(1+e^x)<.3.
assert Q(22, 7)**2/24 + Q(3, 10)/447 < Q(414, 1000)
assert Q(1969, 10000)-Q(55, 100)*tbar > Q(19, 100)
assert Q(408, 1000)-Q(55, 100)*tbar > Q(4, 10)
assert Q(5824, 10000)-Q(55, 100)*tbar > Q(58, 100)
assert Q(415, 1000)-5*tbar > Q(4, 10)
assert 1+Q(55, 100)*tbar < Q(1001, 1000)
assert 12+5*tbar < 13
assert 3+Q(3, 2)*tbar < Q(301, 100)

# Dimensionless moment conditions; j>=632 in the flat case.
j = Q(632)
u0 = Q(138, 1000)
assert Q(104, 1000)*(Q(4, 3)-1/(3*j*j)) > u0
assert Q(4, 5)/(u0*u0*j) < Q(8, 100)
assert 1/(u0*j) < Q(1, 60)
assert Q(194, 1000)**2/(u0**3*j) < Q(29, 100)**2
assert Q(55, 100)*tbar/Q(19, 100) < Q(1, 60)
for ratio in [9/Q(19, 100), 16/Q(4, 10), 13/Q(58, 100)**2]:
    assert ratio*tbar < Q(8, 100)
for square in [9*tbar/Q(19, 100), 16*tbar/Q(4, 10),
               Q(301, 100)**2*tbar/Q(58, 100)**3]:
    assert square < Q(29, 100)**2

# Core Fourier bounds.
phase = Q(29, 100)*Q(27, 8)/(6*Q(77, 80))
central = Q(49, 100)/exp_bounds(Q(90, 77))[1]*(1-phase**2/2)*Q(9, 8)
assert central > Q(168, 1000)
assert Q(29, 100)*27/(6*Q(85, 100)) < Q(3, 2)+Q(7, 100)  # 1.57 < pi/2


def gaussian_tail(c, a):
    return exp_minus_upper(c*a*a)*(a/(2*c)+1/(4*c*c*a))


local_tail = (gaussian_tail(Q(38, 100), Q(3))
              + gaussian_tail(Q(3, 16), Q(6)))/2
assert local_tail < Q(85, 1000)

# Verify the constants in the Abel bound at b.  For each lower bound
# b>=sqrt(sq)*t, prove V0 coefficient - 1/(8*.999*sqrt(sq)) > .0235.
for v0, sq in [(Q(19, 100), Q(5, 6)),
               (Q(225, 1000), Q(15, 32)),
               (Q(24, 100), Q(87, 260))]:
    assert ((v0-Q(235, 10000))*8*Q(999, 1000))**2*sq > 1
assert ((Q(19, 100)-Q(98, 1000))*8*Q(999, 1000))**2*Q(15, 8) > 1
assert Q(19, 100)-1/(8*Q(999, 1000)*5) > Q(1649, 10000)

# sqrt(10)<19/6; 1/sqrt(tbar)=25 sqrt(10)/3.
inverse_sqrt_t_upper = Q(25, 3)*Q(19, 6)
tilt_left = (Q(125, 6)*Q(501, 500)/tbar*inverse_sqrt_t_upper
             * exp_minus_upper(Q(235, 10000)/tbar-Q(1, 4)))
assert tilt_left < Q(41, 1000)
tilt_middle = (Q(44, 7)*Q(501, 500)/tbar**4*inverse_sqrt_t_upper
               * exp_minus_upper(Q(1649, 10000)/tbar-Q(1, 4)))
assert tilt_middle < Q(1, 10**25)
# sqrt(26)<5.1, so 1/(sqrt(26)*tbar)>136 and 2^(1-...)<2^-135.
assert 1/(Q(51, 10)*tbar) > 136
tilt_pi = Q(1002, 100)/tbar**3*inverse_sqrt_t_upper/2**135
assert tilt_pi < Q(1, 10**25)

# Flat-case maxima are at j=632.  sqrt(632)<26, 1/sqrt(3)<3/5.
flat_left = Q(25, 6)*632*26*exp_minus_upper(Q(98, 1000)*632-Q(1, 4))
flat_middle = Q(44, 35)*632**4*26*exp_minus_upper(Q(164, 1000)*632-Q(1, 4))
assert Q(632)/Q(51, 10) > 123
flat_pi = 2*632**3*26/Q(2**122)
assert flat_left < Q(1, 10**20)
assert flat_middle < Q(1, 10**25)
assert flat_pi < Q(1, 10**25)
assert max(tilt_left+tilt_middle+tilt_pi, flat_left+flat_middle+flat_pi) < Q(42, 1000)
assert Q(168, 1000)-Q(85, 1000)-Q(42, 1000) > Q(1, 25)
print('central lower:', float(central))
print('local-tail upper:', float(local_tail))
print('tilted far-tail upper:', float(tilt_left+tilt_middle+tilt_pi))
# Elementary margins in Section 10.
assert Q(5,54)*Q(7,22)-Q(1,50) > 2*391**2*20*exp_minus_upper(Q(391,9))
assert 391*exp_bounds(Q(28))[1] < 2**(111-2)
assert exp_bounds(Q(69,100))[1] < 2
for x,n in [(3,19),(4,50),(9,5777)]:
    assert exp_bounds(Q(x))[0] > n
assert (Q(19**2,2)+16)*Q(69,100) > Q(566,100)*19+4+15
assert (Q(565,100)*19-3)*Q(69,100) > 38+9+4+15
print('PASS: rational constants, moment conditions, Fourier and gap margins')
