"""Check the N=10000 persistence certificate with integer and rational arithmetic.

Run 'python check_persistence.py ./persistence' after compiling persistence.c.
"""
from fractions import Fraction as F
from pathlib import Path
import subprocess
import sys


def require(condition):
    if not condition:
        raise ArithmeticError("certificate check failed")


def log_cutoff():
    # log(10) = 2 atanh(9/11); bound the tail by a geometric series.
    u = F(9, 11)
    m = 70
    lo = 80000 * sum(u**(2*j+1)/(2*j+1) for j in range(m))
    hi = lo + 80000 * u**(2*m+1) / ((2*m+1) * (1-u*u))
    require(92103 < lo < hi < 92104)


def interval(name, lo, hi, digits=15):
    z = 10**digits
    low, high = (lo*z).__floor__(), (hi*z).__ceil__()
    require(0 < low < high < z and high-low <= 2)
    print(f"{name}: (0.{low:0{digits}d}, 0.{high:0{digits}d})")


def main(executable):
    log_cutoff()
    record = {}
    for line in subprocess.check_output([str(Path(executable).resolve())], text=True).splitlines():
        key, a, b = line.split()
        require(key not in record and 0 <= int(b) < 2**64)
        record[key] = int(a) * 2**64 + int(b)
    n, S, e = record['count'], 2**96, 12000
    # Independent check of the number of Farey fractions.
    phi = list(range(10001))
    for p in range(2, 10001):
        if phi[p] == p:
            for j in range(p, 10001, p):
                phi[j] -= phi[j]//p
    require(n == 1 + sum(phi[1:]) == 30397487)
    E = 2*n*e
    D = record['D']
    require(0 < D-E < D+E < S)
    for kind in ('min', 'max'):
        x = record[kind + '_x']
        prefix = record[kind + '_prefix']
        require(S//11 < x < S and 0 <= prefix <= D)
        lo = F(D+9*prefix-10*E, 9*(x+e))
        hi = F(D+9*prefix+10*E, 9*(x-e))
        if kind == 'min':
            require(hi < F(12537, 100000))
        else:
            require(lo > F(12541, 100000))
        interval(kind, lo, hi)
    interval('logarithmic', F(record['measure'], S), F(record['measure']+2*n, S))
    print("All endpoint comparisons and error bounds passed.")


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit("Supply the path to the compiled persistence executable.")
    main(sys.argv[1])
