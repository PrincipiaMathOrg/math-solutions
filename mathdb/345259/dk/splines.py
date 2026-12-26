"""Integer verification of the uniform density inequality in Directions, Section 9."""


def multiply(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def row(previous, m):
    zero = [0] * (m-1)
    p = [zero] + previous + [zero]
    result = []
    for v in range(m):
        a = multiply((v, v+1), p[v+1])
        b = multiply((m-v, m-v-1), p[v])
        assert len(a) == len(b) == m
        result.append([x+y for x, y in zip(a, b)])
    return result


def prove(limit):
    rows = {1: [[1]]}
    for m in range(2, limit+2):
        rows[m] = row(rows[m-1], m)
    count = 0
    for m in range(3, limit):
        for v in range(1, m//2 + 1):
            a = rows[m][v]
            b = rows[m-2][v-1]
            c = rows[m+2][v+1]
            p = [(m+2)**2*m*(m+1)*x - m*m*(m-1)*(m-2)*y
                 for x, y in zip(multiply(a, a), multiply(b, c))]
            assert len(p) == 2*m-1 and min(p) > 0, (m, v, min(p))
            count += len(p)
    return count


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    checked = prove(80)
    assert checked == 164317
    print('PASS: strictly positive spline coefficients,', checked)
