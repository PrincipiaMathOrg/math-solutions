"""Exact rational checks for Limits.tex (Python 3 standard library).

These finite checks do not replace the uniform inequalities in Lemma 3.
The integration-by-parts coefficient identity is checked symbolically.
"""

from fractions import Fraction as Q
from math import comb, factorial

if not __debug__:
    raise RuntimeError("Run without -O: the checks use assert statements")


def add(p, q):
    out = [Q(0)] * max(len(p), len(q))
    for i, value in enumerate(p):
        out[i] += value
    for i, value in enumerate(q):
        out[i] += value
    return out


def scale(p, factor):
    return [factor * value for value in p]


def multiply(p, q):
    out = [Q(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return out


def power(p, exponent):
    out = [Q(1)]
    for _ in range(exponent):
        out = multiply(out, p)
    return out


def derivative(p):
    return [j*p[j] for j in range(1, len(p))] or [Q(0)]


def integrate_to(p, limit):
    return sum(value*limit**(j+1)/(j+1)
               for j, value in enumerate(p))


def marginal_direct(m, k, eta, u):
    """Integrate the original triangle integrand along its u-fiber."""
    upper = min(u/eta, (1-u)/(1-eta))
    U = [u, -eta]
    W = [1-u, -(1-eta)]
    core = multiply(power(U,m-1),power(W,m-1))
    numerator = add(scale(power(U,k),(1-eta)**k),
                    scale(power(W,k),-eta**k))
    h = u*(1-u)
    return m*integrate_to(multiply(core,numerator),upper)/h**m


def marginal_transformed(m, k, eta, u):
    """Evaluate Lemma 3's v-integral by polynomial integration."""
    plus = (1-eta)*u
    minus = eta*(1-u)
    blend = (eta/u)/(eta/u+(1-eta)/(1-u))
    end = 1/max(blend,1-blend)
    one_left = [Q(1), -blend]
    one_right = [Q(1), -(1-blend)]
    P = multiply(one_left,one_right)
    numerator = add(scale(power(one_left,k),plus**k),
                    scale(power(one_right,k),-minus**k))
    kernel = m*integrate_to(multiply(numerator,power(P,m-1)),end)
    kernel /= plus+minus
    mass = m*integrate_to(power(P,m-1),end)
    first = m*integrate_to(multiply([Q(0),Q(1)],power(P,m-1)),end)
    psi = (plus**k-minus**k)/(plus+minus)
    return kernel,psi,mass,first


def check_marginal():
    grid = [Q(1,50),Q(1,5),Q(2,5),Q(1,2),Q(4,5),Q(49,50)]
    count = 0
    largest = (Q(0),None)
    for m in (1,2,4,8,16):
        for k in (1,2,4,7):
            for eta in grid:
                for u in grid:
                    original = marginal_direct(m,k,eta,u)
                    kernel,psi,mass,first = marginal_transformed(m,k,eta,u)
                    assert original == kernel, (m,k,eta,u)
                    assert Q(1) <= mass <= Q(2*m,2*m-1)
                    assert Q(0) <= first <= Q(2,2*m-1)
                    error = abs(kernel-psi)
                    assert error <= Q(2*k+1,2*m-1), (m,k,eta,u)
                    assert error <= Q(2*k+2,m), (m,k,eta,u)
                    ratio = error/Q(2*k+1,2*m-1)
                    if ratio > largest[0]:
                        largest = ratio,(m,k,eta,u)
                    count += 1
    print(f"MARGINAL: {count} exact rational fibers PASS")
    print("largest fraction of Lemma 3 bound:", largest)


def check_kernel_shape():
    """Certify two degree-(2,2) polynomial identities on a 3x3 grid."""
    for q in (Q(0),Q(1,2),Q(1)):
        for v in (Q(0),Q(1,2),Q(1)):
            P=(1-q*v)*(1-(1-q)*v)
            assert P-(1-v)==q*(1-q)*v*v
            assert (1-v/2)**2-P==(q-Q(1,2))**2*v*v
    print("KERNEL SHAPE: two polynomial identities PASS")


def check_integration_by_parts():
    """Polynomial coefficient identity, with arbitrary phi, phi', phi''."""
    # After multiplying by h, the two sides have three coefficients.
    # Each is a polynomial of degree at most two in m and four in u.
    # Equality on 3 x 5 distinct rational nodes certifies equality.
    m_nodes = [Q(1),Q(2),Q(3)]
    u_nodes = [Q(0),Q(1,4),Q(1,2),Q(3,4),Q(1)]
    for m in m_nodes:
        for u in u_nodes:
            h = u*(1-u)
            hp = 1-2*u
            hpp = Q(-2)
            lhs = (m*(m+1)*hp*hp+(m+1)*h*hpp,
                   2*(m+1)*h*hp, h*h)
            rhs = (m*(m+1)*hp*hp-2*(m+1)*h,
                   2*(m+1)*h*hp, h*h)
            assert lhs == rhs

    # Independently differentiate polynomial test functions at m=1..5.
    h_poly = [Q(0),Q(1),Q(-1)]
    hp_poly = derivative(h_poly)
    g_numerator = power(hp_poly,2)
    assert add(g_numerator,scale(add([Q(1)],scale(h_poly,-4)),-1)).count(Q(0)) == 3
    for m in range(1,6):
        for degree in range(6):
            phi = [Q(0)]*degree+[Q(1)]
            lhs = derivative(derivative(multiply(power(h_poly,m+1),phi)))
            rhs = add(
                add(scale(multiply(power(h_poly,m-1),
                                   multiply(g_numerator,phi)),m*(m+1)),
                    scale(multiply(power(h_poly,m),phi),-2*(m+1))),
                add(scale(multiply(power(h_poly,m),
                                   multiply(hp_poly,derivative(phi))),
                          2*(m+1)),
                    multiply(power(h_poly,m+1),
                             derivative(derivative(phi)))))
            assert add(lhs,scale(rhs,-1)).count(Q(0)) == max(len(lhs),len(rhs))
    print("INTEGRATION BY PARTS: symbolic coefficient identity PASS")


def check_evolution_for_powers():
    """Integrate both sides of (l:evol) for polynomial derivative tails."""
    h=[Q(0),Q(1),Q(-1)]
    count=0
    for a,b in ((Q(1),Q(2)),(Q(2),Q(5))):
        gap=b-a
        linear=[a,gap]
        for m in (1,2,3,4):
            for degree in (2,3,4,5):
                F_N=power(linear,degree)
                F_next=scale(power(linear,degree-2),degree*(degree-1))
                for phi_degree in range(4):
                    phi=[Q(0)]*phi_degree+[Q(1)]
                    left=gap*gap*integrate_to(
                        multiply(multiply(power(h,m+1),F_next),phi),Q(1))
                    right=integrate_to(multiply(F_N,
                        derivative(derivative(multiply(power(h,m+1),phi)))),Q(1))
                    assert left==right,(a,b,m,degree,phi_degree)
                    count+=1
    print(f"EVOLUTION: {count} exact polynomial-generator cases PASS")


def triangle_monomial(u_power, w_power):
    return Q(factorial(u_power)*factorial(w_power),
             factorial(u_power+w_power+2))


def power_triangle_integral(m,k,eta,a,b,degree):
    """Direct 2-D triangle integration for F_N(t)=t**degree."""
    # a + (b-a)(U+eta*T), T=1-U-W.
    base = a+(b-a)*eta
    ucoef = (b-a)*(1-eta)
    wcoef = -(b-a)*eta
    total = Q(0)
    for i in range(degree+1):
        for j in range(degree-i+1):
            multinomial = Q(factorial(degree),
                            factorial(i)*factorial(j)*factorial(degree-i-j))
            factor = multinomial*base**(degree-i-j)*ucoef**i*wcoef**j
            total += factor*((1-eta)**k*triangle_monomial(m+k-1+i,m-1+j)
                             -eta**k*triangle_monomial(m-1+i,m+k-1+j))
    return total


def complete_homogeneous(nodes,degree):
    values=[Q(1)]+[Q(0)]*degree
    for node in nodes:
        for j in range(1,degree+1):
            values[j]+=node*values[j-1]
    return values[degree]


def check_power_generators():
    """Compare triangle integration with an independent node formula."""
    count=0
    for a,b in ((Q(1),Q(2)),(Q(2),Q(5))):
        for m,k in ((1,1),(2,1),(2,2),(3,3)):
            alpha,beta=m+k,m
            N=alpha+beta
            d=N+1
            normalizer=Q(factorial(alpha-1)*factorial(beta-1),factorial(d-1))
            for eta in (Q(1,4),Q(2,5),Q(3,4)):
                x=a+(b-a)*eta
                for degree in range(4):
                    direct=power_triangle_integral(m,k,eta,a,b,degree)
                    nodes_plus=[a]*beta+[b]*alpha+[x]
                    nodes_minus=[a]*alpha+[b]*beta+[x]
                    expected=normalizer*((1-eta)**k
                        *complete_homogeneous(nodes_plus,degree)
                        -eta**k*complete_homogeneous(nodes_minus,degree))
                    expected/=comb(d+degree-1,degree)
                    assert direct==expected,(a,b,m,k,eta,degree)
                    count+=1
    print(f"POWER GENERATORS: {count} exact triangle/node identities PASS")


def check_poles():
    """Check the pole benchmark equation exactly for finite cases."""
    count=0
    for a,b,c in ((Q(1),Q(2),Q(0)),(Q(1),Q(4),Q(3)),
                  (Q(2),Q(5),Q(1,2))):
        mean=(a+b)/2-(b-a)**2/(2*(a+b+2*c))
        eta=(mean-a)/(b-a)
        for m,k in ((1,1),(2,1),(2,2),(4,3),(8,1)):
            alpha,beta=m+k,m
            # For F_N(t)=(t+c)^(-d), the Feynman-parameter identity
            # gives E F_N = product of node reciprocals.
            plus=(a+c)**(-beta)*(b+c)**(-alpha)*(mean+c)**(-1)
            minus=(a+c)**(-alpha)*(b+c)**(-beta)*(mean+c)**(-1)
            assert (1-eta)**k*plus==eta**k*minus
            count+=1
    print(f"POLE GENERATORS: {count} exact benchmark equations PASS")


def main():
    check_kernel_shape()
    check_marginal()
    check_integration_by_parts()
    check_evolution_for_powers()
    check_power_generators()
    check_poles()


if __name__ == '__main__':
    main()
