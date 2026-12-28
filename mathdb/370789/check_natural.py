"""Finite probability identities from Rays and Concentration.

Run with Python 3.10+ in the directory containing check_rays.py.
Exact rational comparisons only. No inference from samples to a limit.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import gcd, prod
from check_rays import H, eligible, factors, require, unit_symbol


def factor_at(n, d, p):
    """Local factor at p for the co-divisor d, including the indicator."""
    j = next((a for l, a in factors(d) if l == p), 0)
    v = p**j
    if n % v:
        return F(0)
    mod = 8 if p == 2 else p
    quotient = (n//v)*pow(d//v, -1, mod) % mod
    if p == 2 and not eligible(quotient):
        return F(0)
    return F(p, p-unit_symbol(-quotient, p))


def checked_period():
    """Two calculations of first and mixed second moments on one CRT period."""
    primes = (2, 3, 5)
    periods = (32, 9, 25)
    ds = [2**i*3**j*5**k for i, j, k in product(range(3), range(2), range(2))]
    m = prod(periods)
    total = 0
    for modulus, residue in ((1, 0), (4, 1), (4, 2), (4, 3), (12, 0), (60, 18)):
        require(m % modulus == 0, "period")
        rows = Counter()
        for n in range(residue, m, modulus):
            row = [F(1)]
            for d in ds:
                if n % d or not eligible(n//d):
                    row.append(F(0))
                else:
                    row.append(prod(F(p, p-unit_symbol(-n//d, p)) for p in primes))
            rows[tuple(row)] += 1
        local = []
        for p, span in zip(primes, periods):
            step = gcd(modulus, span)
            local.append([[F(1)]+[factor_at(n, d, p) for d in ds]
                          for n in range(residue % step, span, step)])
        for i in range(len(ds)+1):
            for j in range(i, len(ds)+1):
                direct = sum(r[i]*r[j]*c for r, c in rows.items())/(m//modulus)
                factored = prod(sum(r[i]*r[j] for r in group)/len(group)
                                for group in local)
                require(direct == factored,
                        ("CRT", modulus, residue, i, j, direct, factored))
                total += 1
    print("EXACT period", m, "mixed moment comparisons", total)


def class_fibres():
    """Multiple integers can contribute to the same center."""
    tests = [(9, (11, 47), F(2, 3)), (12, (59, 83, 107), F(13, 6)),
             (4, (10, 1066), F(9, 4))]
    for B, values, expected in tests:
        for u in values:
            require(H(B*u*u)/u == expected, ("level", B, u))
        print("EXACT base", B, "multipliers", values, "H/u", expected,
              "weight at least", sum(F(1, u) for u in values))


def switch_check():
    """Exact odds identity after conditioning a nonempty proposal per block."""
    blocks = ((2, 3), (5, 7), (11, 13), (17, 19))
    # Retain exponents 0, 1 and the event exponent >= 2, represented by 2.
    def law(p, a):
        return F(p-1, p**(a+1)) if a < 2 else F(1, p*p)
    def block_law(block):
        return {prod(p**a for p, a in zip(block, exps)):
                prod(law(p, a) for p, a in zip(block, exps))
                for exps in product(range(3), repeat=len(block))}
    dist = [block_law(block) for block in blocks]
    # A discontinuous example with repetitions, depending on all prime factors.
    def observable(v):
        return ((sum(a for _, a in factors(v))+1)*(v % 13)) % 17
    reference = defaultdict(F)
    switched = defaultdict(F)
    empty = prod(row[1] for row in dist)
    for pattern in product(*(list(row) for row in dist)):
        probability = prod(row[n] for row, n in zip(dist, pattern))
        reference[observable(prod(pattern))] += probability/empty
    # Sum the laws of all finite sets of active switches times their odds.
    for used in product((0, 1), repeat=len(blocks)):
        marked = [row for bit, row in zip(used, dist) if bit]
        odds = prod((1-row[1])/row[1] for row in marked)
        for choices in product(*([n for n in row if n != 1] for row in marked)):
            probability = prod(row[n]/(1-row[1]) for row, n in zip(marked, choices))
            switched[observable(prod(choices))] += odds*probability
    require(switched == reference and sum(reference.values())*empty == 1, "odds")
    print("EXACT switch patterns", prod(map(len, dist)), "levels", len(reference))


if __name__ == "__main__":
    checked_period()
    class_fibres()
    switch_check()
