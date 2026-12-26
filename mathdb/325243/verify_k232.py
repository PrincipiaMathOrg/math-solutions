"""Exact certificate: deg_+((1-2*cos(2*pi/5)z+z²)^232) >= 582.

Let theta=2*pi/5, epsilon=3*pi/10, k=232, n=581, and
tau_i=(10*i-3)/4 (1<=i<=k). Put P(X)=prod_i(tau_i-X) and
Q(X)=exp(i*epsilon)*P(X)*sum_i (a_i+i*b_i)/(X-tau_i).
The a_i,b_i below are integers. Pair symmetry is
a_(k+1-i)=-a_i and b_(k+1-i)=b_i.

For each integer 0<=j<=n, P(j)*sin(theta*j+epsilon)>0:
P and sine start positive, have the same noninteger zeros tau_i,
and change sign together. The program checks exactly that
sum_i (a_i+b_i*cot(theta*j+epsilon))/(j-tau_i)>0.
Thus Im(exp(i*theta*j)*Q(j))>0 for all j. Since deg Q<=k-1,
no nonzero polynomial with nonnegative coefficients of degree <=n
can have a root of order k at exp(i*theta). This is the dual
certificate for the additive excess at least 2.

No external packages are required. Cotangent values at j mod 5 are
u,-u,v,0,-v, where u²=5-2*sqrt(5), v²=5+2*sqrt(5), u,v>0.
All their bounds and all inequalities use rational arithmetic.
"""
from fractions import Fraction as F
from math import isqrt

K = 232
N = 581
COEFFICIENTS = (
    -713515840, -493831909, -142887848, -277382021, -87845313, -211198674, -64237528,
    -176846674, -50601664, -155217536, -41544311, -140130688, -35010378, -128916133,
    -30030578, -120211667, -26082658, -113241825, -22858155, -107529318, -20162139,
    -102762662, -17864863, -98729105, -15876325, -95277941, -14131960, -92299196,
    -12584132, -89710623, -11196853, -87449438, -9942371, -85466875, -8798904,
    -83724509, -7749078, -82191696, -6778840, -80843754, -5876675, -79660652,
    -5033036, -78626043, -4239917, -77726545, -3490535, -76951200, -2779082,
    -76291062, -2100535, -75738886, -1450505, -75288884, -825119, -74936554,
    -220918, -74678537, 365218, -74512530, 936143, -74437224, 1494500,
    -74452271, 2042772, -74558284, 2583330, -74756865, 3118477, -75050663,
    3650488, -75443465, 4181658, -75940335, 4714349, -76547799, 5251040,
    -77274095, 5794393, -78129510, 6347327, -79126837, 6913114, -80281980,
    7495503, -81614789, 8098883, -83150218, 8728506, -84919947, 9390808,
    -86964731, 10093859, -89337868, 10848051, -92110492, 11667144, -95379947,
    12569975, -99283635, 13583333, -104023202, 14747152, -109909807, 16124646,
    -117456806, 17824254, -127594682, 20054900, -142270946, 23302411, -166756308,
    29228833, -229433613, 113458726, -236133617, 428741157, 1000000000, 116691359,
    618590841, 86889476, 501112965, 73873681, 439593978, 66242414, 400620210,
    61127187, 373351698, 57425960, 353082112, 54613521, 337396931, 52403786,
    324913965, 50625977, 314777991, 49171095, 306428193, 47965943, 299479909,
    46959359, 293659726, 46114426, 288767640, 45403803, 284653880, 44806811,
    281204136, 44307539, 278329810, 43893573, 275961393, 43555127, 274043862,
    43284430, 272533406, 43075281, 271395060, 42922737, 270600976, 42822870,
    270129130, 42772594, 269962376, 42769534, 270087725, 42811931, 270495826,
    42898566, 271180578, 43028716, 272138874, 43202113, 273370434, 43418933,
    274877732, 43679785, 276666002, 43985720, 278743323, 44338254, 281120794,
    44739397, 283812797, 45191709, 286837368, 45698363, 290216699, 46263242,
    293977795, 46891052, 298153344, 47587485, 302782841, 48359419, 307914077,
    49215192, 313605097, 50164956, 319926837, 51221169, 326966679, 52399247,
    334833383, 53718496, 343663999, 55203415, 353633835, 56885612, 364971172,
    58806668, 377979703, 61022583, 393074020, 63610963, 410838293, 66683205,
    432128752, 70406487, 458265432, 75046664, 491424834, 81061239, 535550378,
    89333420, 598893635, 101919431, 703783464, 125858027, 970453366, 481497901,
    1000000000,
)


def sqrt_interval(lo, hi, scale):
    def floor_scaled(x):
        return isqrt((x.numerator * scale * scale) // x.denominator)
    lower = F(floor_scaled(lo), scale)
    upper = F(floor_scaled(hi) + 1, scale)
    assert lower * lower <= lo <= hi <= upper * upper
    return lower, upper

def cot_intervals():
    scale = 10**15
    s0, s1 = sqrt_interval(F(5), F(5), scale)
    u0, u1 = sqrt_interval(5 - 2*s1, 5 - 2*s0, scale)
    v0, v1 = sqrt_interval(5 + 2*s0, 5 + 2*s1, scale)
    return ((u0,u1), (-u1,-u0), (v0,v1), (F(0),F(0)), (-v1,-v0))

def verify():
    assert len(COEFFICIENTS) == K and N == 5*K//2 + 1
    half = K//2
    aa = COEFFICIENTS[:half]
    bb = COEFFICIENTS[half:]
    cot = cot_intervals()
    least = None
    least_j = None
    for j in range(N+1):
        p_sign = (-1) ** sum(10*i-3 < 4*j for i in range(1,K+1))
        sine_sign = 1 if j%5 in (0,1) else -1
        assert p_sign == sine_sign
        real = F(0)
        imag = F(0)
        for i in range(half):
            left_den = 4*j - (10*(i+1)-3)
            right_den = 4*j - (10*(K-i)-3)
            assert left_den and right_den
            left = F(4,left_den)
            right = F(4,right_den)
            real += aa[i]*(left-right)
            imag += bb[i]*(left+right)
        lower, upper = cot[j%5]
        bound = real + (lower if imag >= 0 else upper)*imag
        assert bound > 7300, (j,bound)
        if least is None or bound < least:
            least,least_j = bound,j
    print("verified: all",N+1,"dual inequalities strictly positive")
    print("smallest certified lower bound at j =",least_j,"; decimal ~",float(least))
    print("therefore deg_+(p^232) >= 582 > ceil(232*pi/theta)+1 = 581")

if __name__ == "__main__":
    verify()
