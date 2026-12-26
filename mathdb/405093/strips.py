"""Integer certificates for the two infinite boundary strips of Task 2.

The recurrence for K and B is derived from the integral in the manuscript.
Forward differences of the cleared determinants are Newton coefficients.
No floating point, external data, or third-party package is needed.
"""
from math import comb
import sys


def rows(n):
    # Y = z+z^2. The kernel moments begin with 1 and 1+2Y.
    old, cur = [1], [1, 2, 2]
    B = [0, 0, 4, 4, 2]
    for m in range(2, n+1):
        yield m, B
        j = m-1
        old += [0]*4
        cur += [0]*2
        nxt = []
        for k in range(2*m+1):
            a = cur[k]+2*(cur[k-1]+cur[k-2])
            b = old[k]+4*(old[k-1]+old[k-2])
            q, rem = divmod((2*j+3)*a-j*b, j+3)
            assert rem == 0 and q >= 0
            nxt.append(q)
        B += [0]*4
        value = 0
        out = []
        for k in range(2*m+4):
            value += B[k]+3*B[k-1]
            if k >= 3:
                value -= nxt[k-3]+2*cur[k-3]+old[k-3]
            out.append(value)
        assert out.pop() == 0
        assert out[:3] == [0, 0, 4]
        old, cur, B = cur[:-2], nxt, out


def newton(seq, label):
    # The final value checks the difference one order above the degree bound.
    assert seq[0] > 0, (label, 'constant', seq[0])
    n = len(seq)-1
    for j in range(n):
        assert seq[0] >= 0, (label, j, seq[0])
        seq = [b-a for a, b in zip(seq, seq[1:])]
    assert seq == [0], (label, 'degree bound', seq)
    return n


def check(K):
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    assert K >= 3
    lower = [[] for _ in range(K+1)]
    upper = [[] for _ in range(K+1)]
    for m, B in rows(4*K+3):
        cat = comb(2*m, m)//(m+1)
        assert B[-1] == cat and B[-2] == m*cat
        for k in range(max(3, (m+5)//3), min(m, K)+1):
            if m <= 3*k-3:
                lower[k].append(B[k]**2-B[k-1]*B[k+1])
        Q = 1
        for j in range(1, min(m, K)+1):
            if j % 2:
                Q *= 2*(2*m-j)
            if m > max(2, j)+2*j+2*((j+1)//2)+1:
                continue
            a, b, c = B[-j-2:-j+1] if j > 1 else B[-3:]
            val, rem = divmod((b*b-a*c)*Q*Q, cat*cat)
            assert rem == 0, (m, j, rem)
            upper[j].append(val)
        if m % 200 == 0:
            print('Rows through', m, flush=True)

    checked = 0
    for k in range(3, K+1):
        assert len(lower[k]) == 2*k-4+2, (k, len(lower[k]))
        checked += newton(lower[k], ('lower', k))
    print('Lower strip: all m >= k, 3 <= k <=', K, flush=True)
    for j in range(1, K+1):
        degree = 2*j+2*((j+1)//2)
        assert len(upper[j]) == degree+2, (j, len(upper[j]))
        checked += newton(upper[j], ('upper', j))
        if j % 50 == 0:
            print('Upper strip through', j, flush=True)
    print('Upper strip: all m >= max(j,2), 1 <= j <=', K, flush=True)
    print('PASS:', checked, 'nonnegative Newton coefficients. All constant terms positive.')


if __name__ == '__main__':
    check(int(sys.argv[1]) if len(sys.argv) > 1 else 320)

