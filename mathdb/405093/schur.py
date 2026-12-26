"""Fixed Schur-positivity certificate for the two-state recurrence of Poullot.

A table entry (i,j):v means v * h_i(x,y) * (xy)^j. All operations are
integral. Running this file checks the base columns, multipliers and every
coefficient in the invariant-cone argument of Sections 2 and 3.
"""
from collections import defaultdict


class Polynomial(dict):
    def __init__(self, data=0):
        if isinstance(data, int):
            data = {(0, 0): data}
        super().__init__({key: value for key, value in data.items() if value})

    def __add__(self, other):
        out = Polynomial(self)
        for key, v in Polynomial(other).items():
            out[key] = out.get(key, 0) + v
        return Polynomial(out)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({key: -v for key, v in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        out = defaultdict(int)
        for (a, b), value in self.items():
            for (c, d), weight in Polynomial(other).items():
                for j in range(min(a, c) + 1):
                    out[a + c - 2*j, b + d + j] += value * weight
        return Polynomial(out)

    __rmul__ = __mul__

    def positive(self):
        return all(value > 0 for value in self.values())


def h(i):
    return Polynomial({(i, 0): 1})


s = h(1)
t = Polynomial({(0, 1): 1})
w = 1 + s + t
N = [
    [2*s+4*t, s+4*t, s*s-2*t+2*t*s, t],
    [t, 2*s+3*t, t*w, s+t],
    [1+s+2*t, t-1, s+t, Polynomial(-1)],
    [t*w, s*w, 2*t*w, s+t],
]
S = [Polynomial(4), Polynomial(), Polynomial(2), t]
Z = [Polynomial(), s+t, Polynomial(-1), Polynomial()]
basis = [[Polynomial(int(i == j)) for i in range(4)] for j in range(4)]
generators = basis + [Z]
p2 = 10*t*t + 40*h(2)*t + 55*h(4) + 25*h(5) + h(6)
multipliers = [
    Polynomial(),
    p2,
    55*s*t*t + 64*h(3)*t + 25*h(2)*t*t,
    p2 + 70*h(3)*t,
    31*h(3)*t + 89*h(5) + 145*h(4)*t + 65*h(6) + 8*h(7),
]
sizes = [[27, 24, 30, 32], [27, 27, 24, 35], [32, 30, 24, 30],
         [24, 24, 16, 27], [30, 30, 30, 42]]


def dot(row, v):
    return sum((a*b for a, b in zip(row, v)), Polynomial())


def step(v):
    return [dot(row, v) for row in N]


def main():
    v = S
    for r in range(5):
        assert all(a.positive() for a in v)
        assert v[3 if r % 2 == 0 else 0][0, (3*r+2)//2] == 1
        print("Base", r, "term counts", [len(a) for a in v])
        v = step(v)
    for j, (g, p) in enumerate(zip(generators, multipliers)):
        v = g
        for _ in range(5):
            v = step(v)
        assert p.positive()
        assert p == Polynomial({key: -c for key, c in v[2].items() if c < 0})
        rest = [a-p*b for a, b in zip(v, Z)]
        assert all(a.positive() for a in rest)
        assert [len(a) for a in rest] == sizes[j]
        if j == 0:
            assert rest[3][0, 8] == 1
        if j == 3:
            assert rest[0][0, 7] == 1
        print("Generator", j+1, "residual terms", sizes[j])
    row = [4+2*s+t, 8+2*s, 4*s+4*t, Polynomial(4)]
    assert dot(row, Z) == (4+2*s)*(s+t)
    print("PASS: every coefficient in the five-generator certificate.")


if __name__ == "__main__":
    main()
