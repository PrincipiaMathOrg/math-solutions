"""Finite comparisons for the classification in Observations, Section 10.

Python 3.10+ with check_observations.py in the same folder. Integers only.
The positive-sign decoder accesses a prefix and the prescribed progression.
Counterfactual pairs are constructed by congruences, without sampling.
"""
from math import gcd, prod
from check_observations import coefficient, factor, kronecker, require, valuation


def forced(u, m):
    return tuple(p for p, _ in factor(gcd(u, m)) if p % 4 == 3)


def conditions(u, m):
    """Test the two conditions. nu >= v2(m) imposes the same congruence."""
    q = forced(u, m)
    a = gcd(u, m) % 4 != 0 and (not q or
           (len(q) == 1 and u % q[0]**valuation(m, q[0]) == 0))
    v = valuation(m, 2)
    b = not q and any(v < j+3 and (u-3*2**j) % (2**min(v, j+2)) == 0
                      for j in range(2, max(v, 2)+1))
    return a, b


def check_classes():
    expected = {(0, 1): (True, True), (0, 3): (True, False),
                (3, 9): (False, False), (0, 21): (False, False),
                (4, 16): (False, False), (12, 16): (False, True),
                (12, 32): (False, False)}
    for args, value in expected.items():
        require(conditions(*args) == value, ("table", args))
    print("EXACT classification examples", len(expected))


def decode(u, m, data):
    """Return the dyadic data and detectable odd powers and unit symbols."""
    require(not any(conditions(u, m)), "regular input needed")
    q = forced(u, m)
    bound = (len(data)-1)//(4*(1+max(q, default=1)))

    def known(j):
        return data[j] == (1, j)

    if gcd(u, m) % 4 == 0:
        high = True
    else:
        s = known(1)+known(q[0])
        high = s == 2
        nu = 1-s
    if high:
        j = 0
        while 2**j <= bound and known(2**j):
            j += 1
        nu = j+1
    if 2**nu > bound:
        return None
    power = 2**nu
    b = 1 if known(power) else 3
    if b == 3 and not q:
        require(m % (8*power) == 0, "fixed dyadic unit")
        unit = (u//power) % 8
    else:
        t = 1 if b == 1 else q[0]
        witness = power*t
        require(known(witness), "missing dyadic divisor")
        sign, g = data[2*witness]
        require(g == witness, "missing saturation at two")
        units = [i for i in (1, 3, 5, 7) if i % 4 == b and kronecker(i*t, 2) == sign]
        require(len(units) == 1, ("ambiguous", units))
        unit = units[0]
    odd = {}
    for p in range(3, bound+1, 2):
        if factor(p) != ((p, 1),):
            continue
        if nu < 2 and q == (p,):
            require(u % p**valuation(m, p), ("fixed valuation", p))
            e = valuation(u, p)
            odd[p] = (min(p**e, bound+1), kronecker(u//p**e, p), True)
            continue

        def witness(j):
            if nu >= 2:
                return j
            return power*j*(1 if j % 4 == b else next(x for x in q if x != p))

        value = 1
        while value*p <= bound and known(witness(value*p)):
            value *= p
        unit_p = None
        if value*p <= bound:
            d = witness(value)
            sign, g = data[p*d]
            require(g == d and known(d), ("saturation", p, d))
            unit_p = sign*kronecker(d//value, p)
        odd[p] = (value, unit_p, False)
    return nu, unit, odd, bound


def check_regular(limit=720, k=512):
    seen = discarded = powers = signs = 0
    for n in range(1, limit+1):
        data = [None] + [coefficient(n, j, 1) for j in range(1, k+1)]
        for m in range(1, 65):
            u = n % m
            if any(conditions(u, m)):
                continue
            info = decode(u, m, data)
            bound = k//(4*(1+max(forced(u, m), default=1)))
            nu = valuation(n, 2)
            if info is None:
                require(2**nu > bound, ("discarded", n, m))
                discarded += 1
                continue
            recovered, unit, odd, b = info
            require((recovered, unit, b) == (nu, (n//2**nu) % 8, bound),
                    ("dyadic", n, m, info))
            seen += 1
            for p, (value, unit_p, fixed) in odd.items():
                full = p**valuation(n, p)
                if fixed:
                    expect = min(full, bound+1)
                else:
                    expect = full
                    while expect > bound:
                        expect //= p
                require(value == expect, ("power", n, m, p, value, expect))
                powers += 1
                if unit_p is not None:
                    require(unit_p == kronecker(n//full, p), ("unit", n, m, p))
                    signs += 1
                else:
                    require(full*p > bound, ("missed", n, m, p))
    print("EXACT regular cells", seen, "dyadic discards", discarded,
          "odd powers", powers, "unit signs", signs)


def crt_pair(x, a, y, b):
    """Congruences x (mod a) and y (mod b), a,b coprime."""
    return x + a*((y-x)*pow(a, -1, b) % b)


def check_hidden(k=384):
    primes = [p for p in range(3, k+1, 2) if factor(p) == ((p, 1),)]
    count = 0
    # In A, change the sign at 3, preserving the full valuation there.
    # All other small odd prime factors are excluded.
    for nu in (0, 1):
        for b, e in ((1, 1), (3, 2)):
            for lift in (b, b+4):
                twins = []
                for sign in (1, -1):
                    n = crt_pair(2**nu*lift, 2**(nu+3), sign*3**e, 3**(e+1))
                    twins.append(crt_pair(n, 2**(nu+3)*3**(e+1), 1,
                                          prod(p for p in primes if p != 3)))
                check_pair(twins, k, 3, 2**nu*3**e, 3)
                count += 1
    # In B, change just one bit at 2.
    for nu in range(2, 7):
        twins = [crt_pair(2**nu*lift, 2**(nu+3), 1, prod(primes))
                 for lift in (3, 7)]
        check_pair(twins, k, 2, 2**nu, 2**(nu+2))
        count += 1
    print("EXACT indistinguishable pairs", count, "prefix length", k)


def check_pair(pair, k, p, d, m):
    n, n2 = pair
    require(n % m == n2 % m and any(conditions(n % m, m)), "progression")
    for j in range(1, k+1):
        require(coefficient(n, j, 1) == coefficient(n2, j, 1),
                ("visible unit flip", p, d, j))
    first = coefficient(n, p*d, -1)
    second = coefficient(n2, p*d, -1)
    require(first is not None and second is not None and first[1] == second[1] == d
            and first[0] == -second[0], ("opposite sign", p, d))


if __name__ == "__main__":
    check_classes()
    check_regular()
    check_hidden()
