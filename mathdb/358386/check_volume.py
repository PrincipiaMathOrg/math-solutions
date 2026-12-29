"""Exact bounds for the common limiting fraction in the four-index family.

Run python check_volume.py. The point and cut data were selected by
numerical exploration, then verified from scratch with integers and
fractions. No floating-point operations enter the bounds.
"""
from fractions import Fraction as F
from itertools import combinations
from math import gcd
from check_growth import require
from four_factors import FACTORS, coefficients


# Each vector will be checked for nonnegative coefficients, not for
# unimodality. The first three vertices span the triangle d=0.
POINTS = (
    (1,0,0,0), (0,1,0,0), (0,0,1,0),
    (700,2,1,71), (0,26,79,33), (1746,0,8,190),
    (0,630,16,135), (1126,0,109,256), (5,98,161,119),
    (0,227,106,213), (748,0,154,241), (1779,17,0,191),
    (747,2407,0,1755), (6717,0,90,845), (453,1708,85,1390),
    (6531,53,341,1221), (8188,0,206,1187), (863,1002,327,1213),
    (3273,790,369,1416), (2374,447,402,1066), (3608,1342,125,1529),
    (514,1721,18,1285), (1197,712,649,1292), (5506,471,275,1331),
    (836,1755,223,1665), (3737,186,366,1008), (547,1585,121,1371),
    (599,2188,86,1744), (0,2038,207,952), (62,2835,61,706),
    (2699,136,433,889), (1187,0,782,747), (1703,335,768,1152),
    (2565,189,726,1152), (38,3656,0,246), (236,0,1075,254),
    (666,0,795,595), (1009,1431,339,1576), (346,1489,439,1447),
    (435,381,732,776), (5860,666,170,1360), (914,839,395,1152),
    (391,1023,662,1229), (304,2716,0,884), (6076,16,403,1209),
    (2855,741,434,1393), (1170,378,826,1108), (7535,0,266,1201),
    (0,3305,34,428), (635,1496,378,1524), (7369,800,0,1306),
    (2198,1249,290,1537), (1737,2167,0,1690), (589,818,468,1067),
    (33,247,977,362), (315,1928,241,1622), (2198,710,522,1359),
    (5633,606,212,1356), (1817,532,654,1260), (8029,266,125,1228),
    (3622,73,430,964), (81,446,818,600), (574,332,637,766),
    (2016,0,662,839), (0,1707,410,1441), (0,2684,103,728),
    (4692,396,386,1313), (5140,565,87,1075), (8060,0,39,887),
    (2946,298,625,1226), (3561,29,681,1135), (8681,0,163,1172),
    (85,2719,32,604), (3643,349,520,1277), (1068,98,997,917),
    (693,1148,212,1185), (5264,966,116,1420), (96,843,574,907),
    (0,619,737,692), (2703,512,337,1097), (2371,966,122,1128),
    (1841,1079,399,1481), (499,1783,56,1396), (1161,1556,78,1346),
    (1677,182,851,1066), (3938,761,313,1411), (670,542,590,948),
    (2948,907,354,1447), (6088,476,219,1322), (711,2359,19,1753),
    (67,352,887,501), (1598,1458,75,1317), (2627,597,524,1334),
    (6956,94,97,948), (3053,1254,206,1531), (829,1151,504,1418),
    (6,135,1079,199), (258,1307,549,1332), (4076,597,167,1115),
    (117,3179,9,563), (1776,743,268,1080), (1167,936,544,1394),
    (527,1827,39,1399), (118,1330,238,1128), (3412,0,489,923),
    (4712,202,467,1251), (2555,990,97,1125), (1661,163,626,895),
    (470,2054,157,1697), (0,3018,180,1033), (2031,905,454,1426),
    (1850,1492,228,1597), (4055,812,281,1423), (5835,270,323,1281),
    (5855,461,246,1324), (9246,0,116,1149), (582,119,749,641),
    (566,634,823,1074), (585,927,666,1242), (639,0,1190,616),
    (3562,563,434,1349), (2092,325,417,941), (773,301,694,844),
    (8211,80,0,886), (9315,0,110,1145), (5804,0,439,1201),
    (489,1663,98,1385), (4832,882,182,1423), (2554,1342,219,1557),
    (4014,219,323,1023), (4478,472,376,1333), (5999,691,149,1359),
    (44,967,435,927), (563,1747,276,1609), (1975,0,903,998),
    (1674,802,543,1369), (3705,502,445,1332), (1230,0,1020,891),
    (576,1545,133,1363), (4160,937,223,1449), (2621,706,197,1072),
    (3507,760,158,1157), (7179,260,201,1258), (517,1274,508,1395),
    (7145,0,303,1205), (5771,158,375,1250), (2297,148,551,936),
    (1835,509,663,1251), (2269,0,553,801), (2285,475,622,1266),
    (1007,751,666,1268), (562,2891,0,1440), (0,991,790,1030),
    (4441,342,435,1293), (4220,562,366,1358), (6698,455,172,1302),
    (274,707,598,905), (6643,332,222,1283), (2717,900,381,1442),
    (156,519,743,713), (1677,1751,146,1649), (3890,1079,194,1480),
    (1646,381,444,941), (4136,1122,157,1481), (2083,1140,347,1505),
    (1192,504,756,1183), (5625,337,317,1299), (4077,324,483,1280),
    (2308,482,394,1077), (2084,436,666,1235), (2019,1374,258,1569),
    (1271,559,407,995), (1827,912,474,1421), (3642,170,602,1204),
    (4729,506,337,1344), (3155,925,325,1453), (1706,1282,327,1542),
    (7116,471,131,1289), (6013,324,284,1292), (3348,685,201,1145),
    (408,0,995,409), (3030,663,449,1371), (776,0,1134,719),
)

# The coordinates are one million times (radius, cosine).
ANGULAR = (
    (838500,618272), (914500,578276), (952500,578276),
    (819500,581608), (848000,581608), (905000,584942),
    (924000,589941), (791000,593274), (952500,-409959),
    (876500,598273), (857500,603273), (1000000,-394961),
    (952500,-389961), (1000000,-383295), (1000000,-369963),
    (791000,618272), (1000000,-358298), (1000000,-334967),
    (1000000,-321635), (819500,629937), (762500,639936),
    (753000,698263), (1000000,331633), (753000,736593),
    (753000,774922), (772000,798254), (1000000,346632),
    (791000,813252), (772000,814919), (781500,829917),
    (810000,829917), (848000,831584), (1000000,363297),
    (1000000,369963), (800500,839916), (819500,839916),
    (753000,841582), (1000000,376629), (876500,844915),
    (1000000,383295), (838500,849915), (848000,853248),
    (810000,854914), (762500,861581), (1000000,396627),
    (781500,866580), (848000,866580), (829000,869913),
    (895500,406626), (867000,869913), (876500,871580),
    (810000,873246), (838500,874912), (848000,879912),
    (791000,881578), (810000,884912), (848000,886578),
    (838500,483285), (829000,888245), (867000,888245),
    (876500,889911), (886000,889911), (819500,893244),
    (848000,893244), (867000,893244), (895500,894910),
    (876500,896577), (886000,896577), (838500,898244),
    (857500,898244), (914500,899910), (848000,901576),
    (905000,901576), (895500,903243), (924000,903243),
    (933500,903243), (876500,904910), (905000,904910),
    (895500,906576), (924000,906576), (952500,906576),
    (1000000,906576), (914500,908243), (933500,908243),
    (943000,908243), (952500,908243), (1000000,908243),
    (1000000,909909), (1000000,911576), (848000,529947),
    (895500,539946), (876500,543279), (857500,546612),
    (829000,548278), (876500,518282), (876500,566610),
    (819500,521615), (924000,569943), (886000,573276),
    (1000000,-348298),
)

def cosines(t,n):
    out=[F(1),t]
    for j in range(2,n+1):out.append(2*t*out[-1]-out[-2])
    return out[:n+1]


def modsq(f,r,t):
    cs=cosines(t,len(f)-1)
    terms=[(j,c) for j,c in enumerate(f) if c]
    ans=sum(c*c*r**(2*j) for j,c in terms)
    ans+=2*sum(c*d*r**(j+k)*cs[k-j]
               for (j,c),(k,d) in combinations(terms,2))
    return ans


def log_unit(v,n=20):
    """Rational lower and upper bounds of log v, for 1<=v<=2."""
    require(1<=v<=2, "reduced argument")
    y=(v-1)/(v+1)
    s=2*sum(y**(2*j+1)/F(2*j+1) for j in range(n))
    tail=2*y**(2*n+1)/F(2*n+1)/(1-y*y)
    return s,s+tail


def log_bounds(v):
    require(v>0, "logarithm")
    m=F(v);k=0
    while m>=2:m/=2;k+=1
    while m<1:m*=2;k-=1
    lo,hi=log_unit(m)
    l2,u2=log_unit(F(2))
    if k>=0:return lo+k*l2,hi+k*u2
    return lo+k*u2,hi+k*l2


def ceil(v):return -((-v.numerator)//v.denominator)


def rounded_gaps(r,t):
    out=[]
    for f in FACTORS:
        pos=sum(c*r**j for j,c in enumerate(f))
        ms=modsq(f,r,t)
        require(pos>0 and ms>0, "nonzero values")
        # gap=log(pos/|f(z)|)=log(pos^2/ms)/2.
        _,upper=log_bounds(pos*pos/ms)
        out.append(ceil(upper*F(10**9,2)))
    return tuple(out)


def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],
            a[2]*b[0]-a[0]*b[2],
            a[0]*b[1]-a[1]*b[0])


def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def det(a,b,c):return dot(a,cross(b,c))


def hull2(indices,points,drop):
    cyc=((1,2),(2,0),(0,1))[drop]
    xy=lambda i:(points[i][cyc[0]],points[i][cyc[1]])
    seq=sorted(indices,key=xy)
    def turn(i,j,k):
        a,b,c=xy(i),xy(j),xy(k)
        return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    lower=[]
    for i in seq:
        while len(lower)>=2 and turn(lower[-2],lower[-1],i)<=0:lower.pop()
        lower.append(i)
    upper=[]
    for i in reversed(seq):
        while len(upper)>=2 and turn(upper[-2],upper[-1],i)<=0:upper.pop()
        upper.append(i)
    return lower[:-1]+upper[:-1]


def rational_vertices(raw):
    return [tuple(F(t, w) for t in (x,y,z)) for x,y,z,w in raw]


def hull_planes(raw):
    """Supporting faces of the inner hull. Use homogeneous integers."""
    facets = {}
    for i,j,k in combinations(range(len(raw)),3):
        a,b,c,d = raw[i]
        u,v,w,h = raw[j]
        s,t,g,l = raw[k]
        X,Y,Z = cross((d*u-h*a,d*v-h*b,d*w-h*c),
                      (d*s-l*a,d*t-l*b,d*g-l*c))
        if X == Y == Z == 0:
            continue
        A,B,C,H = d*X,d*Y,d*Z,-(a*X+b*Y+c*Z)
        side = 0
        flat = []
        for m,(x,y,z,r) in enumerate(raw):
            value = x*A+y*B+z*C+r*H
            if not value:
                flat.append(m)
                continue
            sign = 1 if value > 0 else -1
            if side and side != sign:
                break
            side = sign
        else:
            require(side != 0, "hull dimension")
            facets[tuple(flat)] = (-side*A,-side*B,-side*C)
    return facets


def volume6(raw, facets):
    """Triangulate every face with exact orientations. Check the edge pairs."""
    v = rational_vertices(raw)
    total = F(0)
    directed = set()
    for indices, normal in facets.items():
        drop = max(range(3), key=lambda h: abs(normal[h]))
        poly = hull2(indices, v, drop)
        require(len(poly) >= 3, "polygon")
        if normal[drop] < 0:
            poly.reverse()
        for i,j in zip(poly,poly[1:]+poly[:1]):
            require((i,j) not in directed, "oriented edge")
            directed.add((i,j))
        p = v[poly[0]]
        for j in range(1,len(poly)-1):
            q,r = v[poly[j]],v[poly[j+1]]
            require(dot(normal,cross(sub(q,p),sub(r,p))) > 0, "orientation")
            total += det(p,q,r)
    require(total > 0 and all((j,i) in directed for i,j in directed), "face pairing")
    return total


def halfspaces():
    # The first three entries are linear coefficients in y, the last
    # the constant. The inwards inequality has nonnegative left side.
    hs = [(1,0,0,0),(0,1,0,0),(0,0,1,0),(-1,-1,-1,1)]
    for a,b in ANGULAR:
        r,t = F(a,10**6), F(b,10**6)
        require(0 < r <= 1 and -1 <= t < 1, "angle")
        g = rounded_gaps(r,t)
        hs.append((20*g[1]-60*g[0],6*g[2]-60*g[0],
                   15*g[3]-60*g[0],60*g[0]))
    return hs


def outer_polytope(hs):
    """All intersections of three independent planes satisfying every cut."""
    vertices = set()
    for a,b,c in combinations(hs,3):
        den = det(a,b,c)
        if den == 0:
            continue
        u,v,w = cross(b,c),cross(c,a),cross(a,b)
        # Solve rows (a,b,c) times the coordinates = negatives of constants.
        xyz = [-a[3]*u[i]-b[3]*v[i]-c[3]*w[i] for i in range(3)]
        f = gcd(den,*xyz) * (1 if den > 0 else -1)
        x,y,z = (i//f for i in xyz)
        d = den//f
        if all(A*x+B*y+C*z+H*d >= 0 for A,B,C,H in hs):
            vertices.add((x,y,z,d))
    raw = sorted(vertices)
    facets = {}
    for A,B,C,H in hs:
        ids = tuple(j for j,(x,y,z,d) in enumerate(raw) if A*x+B*y+C*z+H*d == 0)
        if len(ids) >= 3:
            facets[ids] = (-A,-B,-C)
    return raw,facets


def main():
    require(all(f == f[::-1] for f in FACTORS), "reciprocity")
    points = []
    for x in POINTS:
        require(min(x) >= 0 and sum(x) > 0, "positive degree", x)
        require(all(y >= 0 for y in coefficients(x)), "inner product", x)
        a,b,c,d = x
        points.append((3*b,10*c,4*d,a+3*b+10*c+4*d))
    require(len(set(points)) == len(POINTS), "distinct products")
    inside = hull_planes(points)
    lo = volume6(points,inside)
    print("Inner products, faces:", len(points), len(inside), flush=True)
    raw,facets = outer_polytope(halfspaces())
    hi = volume6(raw,facets)
    print("Outer cuts, vertices, faces:", len(ANGULAR),len(raw),len(facets))
    require(F(74203,100000) < lo < hi < F(74281,100000), "bounds")
    # Extra digits give reproducible outward roundings for the certificate.
    print("Rounded down and up in billionths:", lo.numerator*10**9//lo.denominator,
          ceil(hi*10**9))
    print("0.74203 < 720 vol_3(Sigma) < 0.74281")


if __name__ == "__main__":
    main()
