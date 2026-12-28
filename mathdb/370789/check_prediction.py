"""Finite checks for predictors from one parity's observed coefficients.

Python 3.10+, standard library. The predictor functions never receive N.
Run normally or with python -O from any working directory.
"""
from dataclasses import dataclass
from fractions import Fraction
from math import sqrt
from check_observations import coefficient, factor, kronecker, require, valuation


def primes(limit):
    return tuple(p for p in range(2, limit + 1) if factor(p) == ((p, 1),))


def root(n, e):
    k = 0
    while (k + 1)**e <= n:
        k += 1
    return k


def observe(n, parity, k):
    """The only data-generation boundary that receives hidden N."""
    return tuple(coefficient(n, j, parity) for j in range(1, k + 1))


def get(obs, j):
    require(1 <= j <= len(obs), ("index not observed", j))
    return obs[j - 1]


def sq(obs, j):
    c = get(obs, j)
    return None if c is None else c[1]


def sgn(obs, j):
    c = get(obs, j)
    require(c is not None, ("absent sign", j))
    return c[0]


@dataclass(frozen=True)
class EvenCert:
    p: int
    d: int
    e: int
    witness_sign: int
    unit: int
    odd_mod8: int


def even_certificate(obs, p):
    found = []
    for d in range(1, len(obs)//p + 1):
        if sq(obs, d) != d or sq(obs, p*d) != d:
            continue
        require(sgn(obs, d) == 1, ("divisor sign", p, d))
        e = valuation(d, p)
        d0 = d//p**e
        w = sgn(obs, p*d)
        if p == 2:
            odd_mod8 = ((1 if w == 1 else 5)*d0) % 8
            found.append(EvenCert(p, d, e, w, 0, odd_mod8))
        else:
            found.append(EvenCert(p, d, e, w, w*kronecker(d0, p), 0))
    if not found:
        return None
    first = found[0]
    for other in found[1:]:
        require((other.e, other.unit, other.odd_mod8)
                == (first.e, first.unit, first.odd_mod8),
                ("inconsistent witnesses", first, other))
    return first


def opposite_even(j, cert):
    require(all(p in cert for p, _ in factor(j)), ("missing local", j))
    d = 1
    for p, e in factor(j):
        d *= p**min(e, cert[p].e)
    two = cert[2]
    a = valuation(d, 2)
    if two.e-a == 1:
        return None
    if two.e == a and (-two.odd_mod8*(d//2**a)) % 4 != 1:
        return None
    value = 1
    for p, e in factor(j//d):
        v = cert[p].e
        require(v == valuation(d, p), ("incorrect gcd", j, p))
        d0 = d//p**v
        sym = (kronecker(-two.odd_mod8*d0, 2) if p == 2 else
               kronecker(-1, p)*cert[p].unit*kronecker(d0, p))
        require(sym in (-1, 1), ("nonunit coefficient", j, p))
        value *= sym**e
    return value, d


def predict_even(obs, h):
    cert = {p: c for p in primes(h) if (c := even_certificate(obs, p)) is not None}
    missing = tuple(p for p in primes(h) if p not in cert)
    if 2 in missing or len(missing) > 1:
        return cert, missing, {}
    q = missing[0] if missing else None
    predicted = {j: opposite_even(j, cert) for j in range(1, h + 1)
                 if q is None or j % q}
    return cert, missing, predicted


def even_estimate(predicted):
    return sum(c[0]*sqrt(c[1])/j for j, c in predicted.items()
               if c is not None)



@dataclass
class OddLayer:
    a: int
    bound: int
    kind: str
    anchor: int
    exponents: dict
    divisors: tuple
    signs: dict
    products: dict
    decidable: tuple


def odd_layer(obs, a):
    """Decode one retained negative-sign layer using no hidden modulus."""
    two = 2**a
    b = len(obs)//two
    if b < 4:
        return None

    def eligible_divisor(n):
        return n % 2 == 1 and n <= b and sq(obs, two*n) == two*n

    decidable = tuple(n for n in range(1, b+1, 2) if eligible_divisor(n))
    if eligible_divisor(1):
        kind = "plus" if sq(obs, two*2) == two else "all"
        anchor = 1
    else:
        options = (q for q in primes(b) if q % 4 == 3 and eligible_divisor(q))
        anchor = next(options, None)
        if anchor is None or 2*anchor > b:
            return None
        kind = "minus"

    exponents = {}
    for p in primes(b):
        if p == 2:
            continue
        cutoff = b//anchor if kind == "minus" and p % 4 == 1 else b
        power, j, known = p, 1, 0
        while power <= cutoff:
            if kind == "all":
                more = eligible_divisor(power)
            elif kind == "minus" and p % 4 == 1:
                more = eligible_divisor(anchor*power)
            elif (p % 4 == 1) or ((j % 2 == 0) == (kind == "plus")):
                more = eligible_divisor(power)
            else:
                c = sq(obs, two*power)
                if c is None:
                    more = True
                else:
                    require(c == two*p**(j-1),
                            ("odd exponent test", a, p, j, c))
                    more = False
            if not more:
                break
            known = j
            j += 1
            power *= p
        if known:
            exponents[p] = known

    values = [1]
    for p, e in exponents.items():
        values = [n*p**j for n in values for j in range(e+1)]
    if kind == "plus":
        values = [n for n in values if n % 4 == 1]
    elif kind == "minus":
        values = [n for n in values if n % 4 == 3]
    values = tuple(sorted(values))
    require(tuple(n for n in values if n <= b) == decidable,
            ("decidable divisors", a, kind))

    witness = {}
    for p in primes(b):
        for h in decidable:
            if p*h > b:
                break
            if sq(obs, two*h*p) == two*h:
                key = p, valuation(h, p)
                witness.setdefault(key, (h, sgn(obs, two*h*p)))
    signs, products = {}, {}
    for n in values:
        local, product = {}, Fraction(1)
        for p in primes(b):
            found = witness.get((p, valuation(n, p)))
            if found is None:
                continue
            h, observed_sign = found
            e = valuation(n, p)
            h0, n0 = h//p**e, n//p**e
            char = observed_sign*kronecker(h0, p)*kronecker(n0, p)
            require(char in (-1, 1), ("odd certified sign", a, n, p))
            local[p] = char
            product *= Fraction(p, p-char)
        signs[n] = local
        products[n] = product
    return OddLayer(a, b, kind, anchor, exponents, values,
                    signs, products, decidable)


def predict_odd(obs):
    layers = []
    a = 0
    while 2**a <= len(obs)//4:
        layer = odd_layer(obs, a)
        if layer is not None:
            layers.append(layer)
        a += 1
    return layers


def odd_estimate(layers):
    return sum(float(layer.products[n])/sqrt(2**layer.a*n)
               for layer in layers for n in layer.divisors)



def check_even():
    checked, composite = 0, 0
    cases = ((347, 1000), (308, 7776), (231, 7776),
             (462, 7776), (154, 7776))
    for n, k in cases:
        h = root(k, 5)
        cert, missing, predicted = predict_even(observe(n, 1, k), h)
        for p, c in cert.items():
            require(n % c.d == 0 and c.e == valuation(n, p),
                    ("even divisor/exponent", n, c))
            require(c.witness_sign == kronecker(n//c.d, p),
                    ("even witness sign", n, c))
            if p == 2:
                require(c.odd_mod8 == (n//2**c.e) % 8,
                        ("dyadic residue", n, c))
            else:
                require(c.unit == kronecker(n//p**c.e, p),
                        ("even unit symbol", n, c))
            checked += 1
        for j, c in predicted.items():
            require(c == coefficient(n, j, -1),
                    ("even opposite coefficient", n, j, c))
            composite += len(factor(j)) > 1
        direct_estimate = sum(c[0]*sqrt(c[1])/j for j in predicted
                              if (c := coefficient(n, j, -1)) is not None)
        require(abs(even_estimate(predicted)-direct_estimate) < 1e-12,
                ("even prediction value", n))
        if n == 347:
            require(missing == (3,) and n % 3 != 0
                    and coefficient(n, 3, -1) is not None,
                    ("missing q not dividing N", n, missing))
            for m in range(1, 11):
                base = coefficient(n, m, -1)
                multiple = coefficient(n, 3*m, -1)
                if base is None:
                    require(multiple is None, ("q-free zero", m))
                else:
                    char = kronecker(-(n//base[1]), 3)
                    require(multiple == (base[0]*char, base[1]),
                            ("q-free 1/q identity", m, base, multiple))
        else:
            require(not missing, ("unexpected missing local", n, missing))
    require(composite > 0, "no composite opposite numerators tested")
    return checked, sum(1 for _ in cases), composite


def check_odd():
    checked_layers = checked_divisors = checked_signs = beyond = 0
    beyond_kinds = set()
    composite_numerators = 0
    cases = (
        3*5**2*13**2*1009,
        3*7*5**2*13**2*1009,
        4*3*7*5**2*13**2*1009,
        2*3*7*5**2*13*17*1009,
        2*3*5**2*13**2*1009,
    )
    k = 1000
    for n in cases:
        layers = predict_odd(observe(n, -1, k))
        require(layers, ("no retained layer", n))
        nu = valuation(n, 2)
        oddpart = n//2**nu
        direct_estimate = 0.0
        retained = {layer.a for layer in layers}
        a = 0
        while 2**a <= k//4:
            b = k//2**a
            decidable = {v for v in range(1, b+1, 2)
                if n % (2**a*v) == 0 and (-(n//(2**a*v))) % 4 in (0, 1)}
            should_retain = (1 in decidable or any(
                q in decidable and 2*q <= b for q in primes(b)
                if q % 4 == 3))
            require((a in retained) == should_retain,
                    ("missed/false retained layer", n, a))
            a += 1
        for layer in layers:
            a, b = layer.a, layer.bound
            expected_kind = ("all" if a <= nu-2 else
                             ("plus" if oddpart % 4 == 3 else "minus")
                             if a == nu else "none")
            require(layer.kind == expected_kind,
                    ("wrong layer type", n, a, layer.kind, expected_kind))
            expected_decidable = tuple(v for v in range(1, b+1, 2)
                if n % (2**a*v) == 0 and (-(n//(2**a*v))) % 4 in (0, 1))
            require(layer.decidable == expected_decidable,
                    ("missed decidable divisors", n, a))
            for p in primes(b):
                if p == 2:
                    continue
                cutoff = b//layer.anchor if layer.kind == "minus" and p % 4 == 1 else b
                limit, power = 0, p
                while power <= cutoff:
                    limit += 1
                    power *= p
                expected_e = min(valuation(n, p), limit)
                require(layer.exponents.get(p, 0) == expected_e,
                        ("odd local exponent", n, a, p, expected_e,
                         layer.exponents.get(p, 0)))
            for v in layer.divisors:
                d = 2**a*v
                require(n % d == 0 and (-(n//d)) % 4 in (0, 1),
                        ("false reconstructed divisor", n, a, v))
                if v > b:
                    beyond += 1
                    beyond_kinds.add(layer.kind)
                truth = Fraction(1)
                for p, char in layer.signs[v].items():
                    actual = kronecker(-(n//d), p)
                    require(char == actual, ("odd local sign", n, a, v, p, char, actual))
                    truth *= Fraction(p, p-actual)
                    checked_signs += 1
                    composite_numerators += len(factor(n//d)) > 1
                require(layer.products[v] == truth,
                        ("odd product", n, a, v))
                direct_estimate += float(truth)/sqrt(d)
                checked_divisors += 1
            checked_layers += 1
        require(abs(odd_estimate(layers)-direct_estimate) < 1e-10,
                ("odd prediction value", n))
    require(beyond > 0, "no product of detected powers beyond B")
    require(beyond_kinds == {"all", "plus", "minus"},
            ("missing large-product layer type", beyond_kinds))
    require(composite_numerators > 0, "no composite character numerators")
    return checked_layers, checked_divisors, checked_signs, beyond


def main():
    even = check_even()
    odd = check_odd()
    print("EVEN: cases=%d witnesses=%d composite indices=%d; q∤N checked"
          % (even[1], even[0], even[2]))
    print("ODD: layers=%d divisors=%d local signs=%d beyond B=%d"
          % odd)
    print("All predictor checks passed without hidden N in predictors.")


if __name__ == "__main__":
    main()
