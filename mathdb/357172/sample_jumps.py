"""Numerical illustrations of Garcia's jumps. No external packages.

Use the output file of count_jumps.c as the sole argument. The numerical
moments, truncated products and extrema are not certified bounds.
"""
from collections import defaultdict
from math import isqrt, sqrt, pi, fsum
from pathlib import Path
import sys


def sieves(limit):
    prime = bytearray([1])*(limit+1)
    prime[:2] = b"\0\0"
    sf = bytearray([1])*(limit+1)
    for p in range(2, isqrt(limit)+1):
        if prime[p]:
            prime[p*p::p] = bytes((limit-p*p)//p+1)
            sf[p*p::p*p] = bytes(limit//(p*p))
    return prime, sf


def euler_means(prime):
    """Accelerate the products using their common factors from odd primes."""
    # Standard alternating sums and a rapidly converging zeta(3) sum.
    t = 2**(-1.5)
    z = fsum((1 if j % 2 else -1)*j**(-1.5) for j in range(1, 500001))/(1-2*t)
    beta = fsum((1 if j % 2 else -1)*(2*j-1)**(-1.5) for j in range(1, 500001))
    factor = (pi**3/32) / ((1-t*t)*fsum(j**(-3.) for j in range(1, 500001)))
    u, v = (1-t)*z*factor, beta*factor
    result = {}
    for name in ("all", "squarefree", "prime"):
        a, b = u, v
        if name != "all":
            for p in range(3, len(prime), 4):
                if not prime[p]:
                    continue
                x = p**(-1.5)
                for y in (x, -x):
                    f0 = (1+(p+1)/(p-1)*y)/(1+y*y)
                    f = f0 if name == "prime" else (p*f0+1-y*f0)/(p+1)
                    ratio = f*(1+y*y)/(1+y)
                    if y > 0:
                        a *= ratio
                    else:
                        b *= ratio
        result[name] = -((t+.5)*a-.5*b)/(2*pi)
    return result


def main():
    pairs = [tuple(map(int, ln.split())) for ln in Path(sys.argv[1]).read_text().splitlines()]
    end = pairs[-1][0]
    prime, sf = sieves(4*end)
    if len(pairs) != end-3:
        raise ValueError("count file length")
    results = defaultdict(list)
    for n, (index, j) in enumerate(pairs, 4):
        if n != index or j < 0 or j > n+1:
            raise ValueError((index, j))
        p = 4*n-1
        if n <= 1200 or n % 9973 == 0 or n == end:
            direct = sum((k-1)**2 % p + (k+1-3*n) % p >= p for k in range(2, n+3))
            if j != direct:
                raise ValueError((n, j, direct))
        val = (8*j-3*n)/(8*sqrt(p))
        for name, keep in (("all", True), ("squarefree", sf[p]), ("prime", prime[p])):
            if keep:
                results[name].append(val)
                results[name, p % 16].append(val)
        if n in (10000, 100000, end):
            print("n through", n)
            for s in ("all", "squarefree", "prime"):
                a = results[s]
                mean = fsum(a)/len(a)
                std = sqrt(fsum((v-mean)**2 for v in a)/len(a))
                means = [fsum(results[s, r])/len(results[s, r]) for r in (3, 7, 11, 15)
                         if results[s, r]]
                print(f"{s:10s} {len(a):7d} {mean: .7f} {std:.7f}   ",
                      " ".join(f"{x: .7f}" for x in means))
    for k, v in euler_means(prime).items():
        print(f"{k:10s} predicted limiting mean (truncated) {v:.8f}")


if __name__ == "__main__":
    main()
