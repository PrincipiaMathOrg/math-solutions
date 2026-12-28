"""Certified finite checks for the Bernoulli-order observation formulas.

Python 3.10+, standard library only. Run with or without -O from any cwd.
The high-order observation is enclosed by rational dyadic intervals; no
floating point approximation or external file is used. Finite integer
examples do not certify the profinite almost-sure reconstruction claims.
"""

from functools import lru_cache
from math import gcd, isqrt, prod


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


@lru_cache(None)
def factor(n):
    require(n >= 1, ("nonpositive factor input", n))
    out = []
    p = 2
    while p * p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            out.append((p, e))
        p = 3 if p == 2 else p + 2
    if n > 1:
        out.append((n, 1))
    return tuple(out)


@lru_cache(None)
def divisors(n):
    ds = [1]
    for p, e in factor(n):
        ds = [d * p ** a for d in ds for a in range(e + 1)]
    return tuple(sorted(ds))


def valuation(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def eligible(discriminant):
    return discriminant % 4 in (0, 1)


def kronecker(discriminant, denominator):
    """Kronecker symbol (D/n) for integer D and positive n, exactly."""
    require(denominator >= 1, ("denominator", denominator))
    value = 1
    for p, e in factor(denominator):
        if discriminant % p == 0:
            return 0
        if p == 2:
            symbol = 1 if discriminant % 8 in (1, 7) else -1
        else:
            residue = pow(discriminant % p, (p - 1) // 2, p)
            require(residue in (1, p - 1), ("Euler symbol", discriminant, p))
            symbol = 1 if residue == 1 else -1
        value *= symbol ** e
    return value


def coefficient(modulus, index, sign):
    """C_index^sign = 0 or +/-sqrt(d), returned as None or (sign,d)."""
    require(modulus >= 1 and index >= 1 and sign in (-1, 1), "coefficient input")
    d = gcd(modulus, index)
    disc = sign * (modulus // d)
    if not eligible(disc):
        return None
    symbol = kronecker(disc, index // d)
    require(symbol in (-1, 1), ("gcd residue must be a unit", modulus, index))
    return symbol, d


def direct_terms(modulus, index, sign):
    """Expand the source divisor sum without using the gcd simplification."""
    out = []
    for d in divisors(modulus):
        if index % d == 0 and eligible(sign * (modulus // d)):
            symbol = kronecker(sign * (modulus // d), index // d)
            if symbol:
                out.append((d, symbol))
    return out


def ceil_div(n, d):
    return (n + d - 1) // d


def sqrt_interval(d, scale):
    if d == 0:
        return 0, 0
    low = isqrt(d * scale * scale)
    return low, low + (0 if low * low == d * scale * scale else 1)


def value_interval(coef, scale):
    if coef is None:
        return 0, 0
    sign, d = coef
    low, high = sqrt_interval(d, scale)
    return (low, high) if sign == 1 else (-high, -low)


def term_interval(coef, denominator, scale):
    low, high = value_interval(coef, scale)
    return low // denominator, ceil_div(high, denominator)


def observation_interval(modulus, order, alphabet_limit, cutoff, scale):
    """Enclose F_order(N) plus every allowed perturbation on a 1/scale grid."""
    low = high = 0
    for index in range(1, cutoff + 1):
        lo, hi = term_interval(coefficient(modulus, index, (-1) ** order),
                               index ** order, scale)
        low += lo
        high += hi
    # |C_k|<=sqrt(k)<=k and integral tail of x^(1-order), order>2.
    tail = ceil_div(scale, (order - 2) * cutoff ** (order - 2))
    root_up = isqrt(alphabet_limit) + 1
    # This radius is below K^-r/(8 sqrt(K)), including grid rounding.
    noise = ceil_div(scale, 16 * root_up * alphabet_limit ** order)
    require(scale >= 16 * root_up * alphabet_limit ** order,
            "grid too coarse for certified noise")
    require(noise * 8 * root_up * alphabet_limit ** order <= scale,
            "noise exceeds the source threshold")
    return low - tail - noise, high + tail + noise


def decode(observation, order, limit, scale):
    decoded = []
    previous_low = previous_high = 0
    for index in range(1, limit + 1):
        denominator = index ** order
        residual = ((observation[0] - previous_high) * denominator,
                    (observation[1] - previous_low) * denominator)
        alphabet = [None]
        for d in divisors(index):
            alphabet.extend(((1, d), (-1, d)))
        margin = scale // (8 * (isqrt(index) + 1))
        choices = []
        for c in alphabet:
            c_low, c_high = value_interval(c, scale)
            if c_low - margin <= residual[0] and residual[1] <= c_high + margin:
                choices.append(c)
        require(len(choices) == 1,
                ("nonunique stable digit", index, len(choices)))
        chosen = choices[0]
        decoded.append(chosen)
        lo, hi = term_interval(chosen, denominator, scale)
        previous_low += lo
        previous_high += hi
    return decoded


def check_gcd_identity():
    count = nonzero = 0
    for modulus in range(1, 41):
        for index in range(1, 46):
            for sign in (-1, 1):
                terms = direct_terms(modulus, index, sign)
                c = coefficient(modulus, index, sign)
                expected = [] if c is None else [(c[1], c[0])]
                require(terms == expected,
                        ("gcd simplification", modulus, index, sign, terms, expected))
                count += 1
                nonzero += c is not None
    for modulus, index, sign, expected in (
        (3, 1, -1, (1, 1)), (3, 1, 1, None),
        (4, 1, 1, (1, 1)), (4, 3, 1, (1, 1)),
        (8, 3, 1, (-1, 1)), (10, 2, 1, (1, 2)),
        (10, 4, 1, (-1, 2)), (12, 6, -1, None),
    ):
        require(coefficient(modulus, index, sign) == expected,
                ("dyadic/parity/residue witness", modulus, index, sign))
    odd_zero = (1, 2, 5, 10, 25)
    for modulus in odd_zero:
        require(all(not eligible(-(modulus // d)) for d in divisors(modulus)),
                ("odd zero classification", modulus))
        require(all(coefficient(modulus, j, -1) is None for j in range(1, 101)),
                ("odd zero coefficients", modulus))
    return count, nonzero, odd_zero


def stable_case(modulus, order, limit=30, cutoff=60):
    require(order - 1 >= (limit + 1) * (16 * limit - 1).bit_length(),
            "conservative integer form of high-order condition")
    bits = order * limit.bit_length() + 100
    scale = 1 << bits
    observed = observation_interval(modulus, order, limit, cutoff, scale)
    digits = decode(observed, order, limit, scale)
    require(all(digits[j - 1] == coefficient(modulus, j, (-1) ** order)
                for j in range(1, limit + 1)),
            ("decoded coefficients", modulus, order))
    return digits


def check_identification_and_opposite_parity():
    witnesses = []
    for modulus in range(1, 7):
        digits = stable_case(modulus, 300)
        candidates = [j for j, c in enumerate(digits, 1)
                      if c is not None and c[1] == j]
        recovered = max(candidates)
        require(recovered == modulus, ("even order identifies integer", modulus, recovered))
        local_valuations = {}
        for p in (2, 3, 5):
            possible = [d for d in range(1, 30 // p + 1)
                        if digits[d - 1] is not None and digits[d - 1][1] == d
                        and digits[p * d - 1] is not None
                        and digits[p * d - 1][1] == d]
            require(possible, ("missing prime witness", modulus, p))
            d = possible[0]
            require(digits[d - 1][0] == 1, ("positive divisor witness", modulus, p, d))
            recovered_v = valuation(d, p)
            local_valuations[p] = recovered_v
            recovered_unit = digits[p * d - 1][0] * digits[d - 1][0]
            require(recovered_v == valuation(modulus, p),
                    ("valuation witness", modulus, p, d))
            require(recovered_unit == kronecker(modulus // d, p),
                    ("unit symbol witness", modulus, p, d))
            witnesses.append((modulus, p, d, recovered_v, recovered_unit))
        # Here all prime factors are among 2,3,5. Rebuild N independently
        # from the local valuation certificates, then change the parity.
        rebuilt = prod(p ** local_valuations[p] for p in (2, 3, 5))
        require(rebuilt == modulus, ("rebuild from local witnesses", modulus, rebuilt))
        reconstructed_odd = [coefficient(rebuilt, j, -1) for j in range(1, 6)]
        require(reconstructed_odd == [coefficient(modulus, j, -1)
                                      for j in range(1, 6)],
                ("opposite parity", modulus))
    for modulus in (3, 4, 6):
        stable_case(modulus, 301)
    return witnesses


def main():
    count, nonzero, odd_zero = check_gcd_identity()
    witnesses = check_identification_and_opposite_parity()
    print("EXACT gcd coefficients", count, "nonzero", nonzero)
    print("EXACT odd-order zero moduli", odd_zero)
    print("CERTIFIED noisy decoding K=30 T=60 even r=300 N=1..6; odd r=301 N=3,4,6")
    print("CERTIFIED even-order integer identification N=1..6")
    print("CERTIFIED witnesses p=2,3,5 and opposite parity coefficients:", len(witnesses))
    print("WITNESS N=5", [w for w in witnesses if w[0] == 5])


if __name__ == "__main__":
    main()
