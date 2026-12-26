"""Exact diagonal gamma polynomials Q_j from the differential operator in the Principia note for MathDB 340676."""
from __future__ import annotations

from sys import argv


def gamma_polynomials(J):
    """Return coefficient lists of Q_0,...,Q_J in increasing powers of h."""
    D = J // 2 + 2
    terms = [[0] * D for _ in range(J + 2)]
    terms[0][0] = terms[1][0] = 1
    for k in range(2, J + 2):
        terms[k][1] = 1
    out = []
    for j in range(J + 1):
        out.append(terms[0][:j // 2 + 1])
        if j == J:
            break
        nxt = [[0] * D for _ in range(J - j + 1)]
        prefix = [0] * D
        for k in range(J - j + 1):
            if k >= 2:
                for r in range(D):
                    prefix[r] += (k - 1) * terms[k - 1][r]
            for r in range(D):
                nxt[k][r] = (k + 1) * terms[k + 1][r] + k * terms[k][r]
                if r:
                    nxt[k][r] += prefix[r - 1]
        terms = nxt
    return out


if __name__ == '__main__':
    J = int(argv[1]) if len(argv) > 1 else 16
    for j, q in enumerate(gamma_polynomials(J)):
        print(j, q)
