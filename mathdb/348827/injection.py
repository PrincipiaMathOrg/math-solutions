"""Chain and endpoint injection for subsets of {1,3,...,2j-1}.

A subset is a tuple (middle, pairs), where middle is 0 in the even case.
Pair symbols 0,1,2,3 mean empty, lower only, upper only, full.
The inverse returns None exactly on an omitted target. For j=6,k=2 no
injection exists. Run with assertions enabled for the exhaustive checks.
"""
from functools import lru_cache
from itertools import product


class Row:
    def __init__(self, j):
        if j < 3:
            raise ValueError(j)
        self.j, self.p, self.odd = j, j//2, j % 2
        self.zero, self.one = (0, 3) if self.odd else (1, 2)
        self.weights = []
        for i in range(self.p):
            low = 2*i+1
            high = 2*j-low if self.odd else low+j
            self.weights.append((0, low, high, low+high))
        self.count = lru_cache(None)(self._count)

    def weight(self, subset):
        middle, pairs = subset
        return middle*self.j + sum(self.weights[i][a] for i, a in enumerate(pairs))

    def local(self, subset, up):
        middle, pairs = subset
        if self.odd and middle == int(not up):
            return 1-middle, pairs
        zeros, ones = [], []
        for i, a in enumerate(pairs):
            if a == self.one:
                ones.append(i)
            elif a == self.zero:
                if ones:
                    ones.pop()
                else:
                    zeros.append(i)
        if not (zeros if up else ones):
            return None
        i, new = (zeros[-1], self.one) if up else (ones[0], self.zero)
        return (self.odd-middle, pairs[:i] + (new,) + pairs[i+1:])

    def step(self, i, remaining, ones, free_zero, a):
        if a == self.one:
            ones += 1
        elif a == self.zero:
            if ones:
                ones -= 1
            else:
                free_zero = True
        return i+1, remaining-self.weights[i][a], ones, free_zero

    def _count(self, top, i, remaining, ones, free_zero):
        if remaining < 0 or (top and free_zero):
            return 0
        if i == self.p:
            return int(remaining == 0 and (top or not ones))
        return sum(self.count(top, *self.step(i, remaining, ones, free_zero, a))
                   for a in range(4))

    def start(self, top, k):
        # For odd j, unmatched sources contain the middle part.
        return 0, self.j*(k-int(top and self.odd)), 0, False

    def size(self, top, k):
        return self.count(top, *self.start(top, k))

    def rank(self, top, k, subset):
        middle, pairs = subset
        if middle != int(top and self.odd) or len(pairs) != self.p:
            raise ValueError("wrong endpoint word")
        state = self.start(top, k)
        rank = 0
        for symbol in pairs:
            rank += sum(self.count(top, *self.step(*state, a)) for a in range(symbol))
            state = self.step(*state, symbol)
        if not self.count(top, *state):
            raise ValueError("not an endpoint of the prescribed weight")
        return rank

    def unrank(self, top, k, rank):
        if not 0 <= rank < self.size(top, k):
            raise ValueError("rank exceeds the endpoint count")
        state = self.start(top, k)
        word = []
        for _ in range(self.p):
            for a in range(4):
                next_state = self.step(*state, a)
                count = self.count(top, *next_state)
                if rank < count:
                    word.append(a)
                    state = next_state
                    break
                rank -= count
            else:
                raise ArithmeticError("inconsistent suffix count")
        return int(top and self.odd), tuple(word)

    def forward(self, k, subset):
        image = self.local(subset, True)
        if image is not None:
            return image
        return self.unrank(False, k+1, self.rank(True, k, subset))

    def inverse(self, k, subset):
        original = self.local(subset, False)
        if original is not None:
            return original
        rank = self.rank(False, k+1, subset)
        return self.unrank(True, k, rank) if rank < self.size(True, k) else None


def test():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    checked = local = omitted = 0
    for j in range(3, 19):
        row = Row(j)
        layers = [[] for _ in range(j+1)]
        for middle in range(1+row.odd):
            for pairs in product(range(4), repeat=row.p):
                subset = (middle, pairs)
                k, r = divmod(row.weight(subset), j)
                if r == 0:
                    layers[k].append(subset)
        for k in range(1, j//2):
            a, b = layers[k], layers[k+1]
            nt, nb = row.size(True, k), row.size(False, k+1)
            assert nb-nt == len(b)-len(a)
            if (j,k) == (6,2):
                assert nb-nt == -1
                continue
            assert nt <= nb
            images = set()
            for s in a:
                t = row.forward(k, s)
                assert row.weight(t) == (k+1)*j
                assert t not in images and row.inverse(k,t) == s
                images.add(t)
                checked += 1
            miss = [s for s in b if row.inverse(k,s) is None]
            assert set(b)-images == set(miss)
            assert miss == [row.unrank(False,k+1,i) for i in range(nt,nb)]
            local += len(a)-nt
            omitted += len(miss)
        row.count.cache_clear()
    print(f"Checked {checked} images through j=18, with {local} local matches.")
    print(f"Verified inverses and the exact lists of {omitted} omitted targets.")


if __name__ == "__main__":
    test()
