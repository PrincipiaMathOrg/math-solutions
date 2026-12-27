"""Finite exact checks for Ensembles.tex (Python 3.10+, standard library).

Run normally, without -O: python check_ensembles.py

Size and perimeter are computed by direct partition enumeration and by
independent products/recurrences. The maximum ensemble has infinitely many
partitions at each fixed maximum; its exact point mass is H_n-H_(n-1),
never a finite-length truncation. These finite checks do not prove any
asymptotic assertion or a uniform error bound.
"""

from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Run without -O; this verifier uses assert")


def first_primes(count):
    primes = []
    candidate = 2
    while len(primes) < count:
        if all(candidate % p for p in primes if p*p <= candidate):
            primes.append(candidate)
        candidate += 1
    return [None] + primes  # one-based index, matching p_j in the paper


def weights(primes, n, z, shift, power):
    return [F(0)] + [z / primes[j+shift]**power for j in range(1, n+1)]


def direct_size_and_perimeter(q, limit, distinct):
    """Enumerate every partition with size<=limit or perimeter<=limit."""
    size = [F(0)]*(limit+1)
    perimeter = [F(0)]*(limit+1)
    size[0] = 1  # the empty partition, counted once only

    def visit(largest, last, length, total_size, weight):
        per = largest+length-1
        if total_size <= limit:
            size[total_size] += weight
        if per <= limit:
            perimeter[per] += weight
        next_max = last-1 if distinct else last
        for part in range(1, next_max+1):
            new_size = total_size+part
            new_per = largest+length
            if new_size <= limit or new_per <= limit:
                visit(largest, part, length+1, new_size, weight*q[part])

    for largest in range(1, limit+1):
        visit(largest, largest, 1, largest, q[largest])
    return size, perimeter


def size_by_product_and_recurrence(q, limit, distinct):
    # Product in the size variable: (1-q_j t^j)^-1 or (1+q_j t^j).
    product = [F(1)]+[F(0)]*limit
    for part in range(1, limit+1):
        indices = (range(limit, part-1, -1) if distinct
                   else range(part, limit+1))
        for n in indices:
            product[n] += q[part]*product[n-part]

    # Logarithmic derivative kernel. Signs alternate only for distinct parts.
    a = [F(0)]*(limit+1)
    for k in range(1, limit+1):
        for part in range(1, k+1):
            if k % part == 0:
                copies = k//part
                sign = (-1)**(copies-1) if distinct else 1
                a[k] += sign*part*q[part]**copies
    recurrence = [F(1)]+[F(0)]*limit
    for n in range(1, limit+1):
        recurrence[n] = sum(a[k]*recurrence[n-k]
                            for k in range(1, n+1))/n
    return product, recurrence


def length_products(q, limit, distinct):
    # H_k(t)=prod_(j<=k)(1-q_j t)^-1 or prod_(j<=k)(1+q_j t).
    h = [[F(1)]+[F(0)]*limit]
    for j in range(1, limit+1):
        coeff = list(h[-1])
        indices = (range(limit, 0, -1) if distinct
                   else range(1, limit+1))
        for r in indices:
            coeff[r] += q[j]*coeff[r-1]
        h.append(coeff)
    return h


def perimeter_by_largest_part(q, h, limit, distinct):
    point = [F(0)]*(limit+1)
    for n in range(1, limit+1):
        for k in range(1, n+1):
            residual_length = n-k
            residual_max = k-1 if distinct else k
            point[n] += q[k]*h[residual_max][residual_length]
    return point


def maximum_by_infinite_product(q, limit, distinct):
    H = [F(1)]
    point = [F(0)]*(limit+1)
    for n in range(1, limit+1):
        H.append(H[-1]*(1+q[n] if distinct else 1/(1-q[n])))
        point[n] = H[n]-H[n-1]
        # Exact sum over every multiplicity at the maximal part.
        expected = q[n]*H[n-1] if distinct else q[n]*H[n]
        assert point[n] == expected
    return point, H


def cumulative(point, empty_once):
    out = [F(1) if empty_once else point[0]]
    for n in range(1, len(point)):
        out.append(out[-1]+point[n])
    return out


def check_case(name, limit, z, shift, power, distinct):
    primes = first_primes(limit+shift)
    q = weights(primes, limit, z, shift, power)
    assert all(0 < q[j] < 1 for j in range(1, limit+1))

    direct_s, direct_p = direct_size_and_perimeter(q, limit, distinct)
    product_s, recurrence_s = size_by_product_and_recurrence(q, limit, distinct)
    h = length_products(q, limit, distinct)
    formula_p = perimeter_by_largest_part(q, h, limit, distinct)
    formula_m, H = maximum_by_infinite_product(q, limit, distinct)

    assert direct_s == product_s == recurrence_s
    assert direct_p == formula_p
    assert cumulative(direct_s, True) == cumulative(product_s, True)
    assert cumulative(direct_p, True) == cumulative(formula_p, True)
    assert cumulative(formula_m, True) == H
    assert H[0] == 1 and direct_s[0] == 1 and direct_p[0] == 0
    print(f"{name}: exact size/perimeter enumeration, products, recurrence, maximum differences")


def check_original_kernel():
    # Finite audit of the unrestricted kernel bounds used in Section 9.
    limit = 100
    primes = first_primes(limit)
    q = weights(primes, limit, F(1), 0, 1)
    for k in range(1, limit+1):
        e = sum(F(part, primes[part]**(k//part))
                for part in range(1, k+1)
                if k % part == 0 and k//part >= 2)
        a = F(k, primes[k])+e
        assert 0 <= e <= F(6, k)
        assert 0 <= a <= 2
    print("ordinary kernel: 100 exact finite cases of a_k<=2 and e_k<=6/k")


def main():
    cases = [
        ("ordinary unrestricted", 9, F(1), 0, 1, False),
        ("ordinary distinct", 9, F(1), 0, 1, True),
        ("shifted rational unrestricted", 9, F(3, 2), 1, 1, False),
        ("shifted rational distinct", 9, F(4, 3), 1, 1, True),
        ("square power unrestricted", 9, F(3, 2), 0, 2, False),
        ("square power distinct", 9, F(2), 0, 2, True),
    ]
    for case in cases:
        check_case(*case)
    check_original_kernel()
    print("All finite ensemble checks passed; no asymptotic claim is tested.")


if __name__ == "__main__":
    main()
