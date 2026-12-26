"""A reversible code for Early's canonical 2-standard composite partitions.

Leaves are integers, a tree node is a cycle of nonempty sets of child trees,
and a forest is a nonempty frozenset of trees. A decorated increasing tree is
(label, ordered children, unmarked gap counts, branch bits, optional bits).
All choices are deterministic. Uses only the Python standard library.
"""
from collections import Counter
from itertools import chain
from math import comb
from sys import argv


def check(ok, *args):
    if not ok:
        raise ValueError(args)


def least(t):
    return t if isinstance(t, int) else min(least(u) for block in t for u in block)


def rotate(blocks):
    """Cycle in standard order with its minimum label in the first block."""
    i = min(range(len(blocks)), key=lambda i: min(least(t) for t in blocks[i]))
    return tuple(blocks[i:]) + tuple(blocks[:i])


def canonical(top, cycles):
    return frozenset(top), tuple(sorted(map(rotate, cycles), key=lambda c: min(c[0])))


def unpack(blade):
    """Canonical object -> unordered forest of necklaces."""
    top, raw = blade
    n = len(top) + sum(len(b) for c in raw for b in c)
    leaves = n-len(raw)
    ready = {v: v for v in range(2, leaves+1)}
    groups = list(raw)
    next_label = leaves+1
    while groups:
        eligible = [c for c in groups if all(i in ready for b in c for i in b)]
        if not eligible:
            break
        c = min(eligible, key=lambda t: min(t[0]))
        groups.remove(c)
        ready[next_label] = rotate([frozenset(ready[i] for i in b) for b in c])
        next_label += 1
    spine = {}
    for c in groups:
        unresolved = [i for b in c for i in b if i not in ready]
        check(len(unresolved) == 1)
        spine[unresolved[0]] = c
    child = 1
    for port in range(n, next_label-1, -1):
        c = spine[port]
        child = rotate([frozenset(child if i == port else ready[i] for i in block)
                        for block in c])
    return frozenset([child] + [ready[i] for i in top if i != 1])


def split(forest):
    """Separate the path to the least leaf from the other roots."""
    node = min(forest, key=least)
    top = forest - {node}
    path = []
    while not isinstance(node, int):
        # The marked child lies in the first block of this rotated cycle.
        child = min(node[0], key=least)
        path.append((node, child))
        node = child
    return node, top, path


def pack(forest):
    """Inverse of unpack."""
    label, top, path = split(forest)
    check(label == 1)
    ordinary = set()
    codes = {}

    def gather(t):
        if isinstance(t, int):
            codes[t] = t
        else:
            ordinary.add(t)
            for child in chain.from_iterable(t):
                gather(child)

    for t in top:
        gather(t)
    for node, child in path:
        for t in chain.from_iterable(node):
            if t != child:
                gather(t)
    next_label = len(codes)+2
    cycles = []
    while ordinary:
        eligible = [t for t in ordinary if all(c in codes for c in chain.from_iterable(t))]
        node = min(eligible, key=lambda t: min(codes[c] for c in chain.from_iterable(t)))
        cycles.append(tuple(frozenset(codes[c] for c in block) for block in node))
        codes[node] = next_label
        next_label += 1
        ordinary.remove(node)
    for node, child in path:
        cycles.append(tuple(frozenset(next_label if t == child else codes[t] for t in b)
                            for b in node))
        next_label += 1
    return canonical([1] + [codes[t] for t in top], cycles)


def decorate(forest):
    """A marked path gives ordered side forests, separated by records."""
    label, top, path = split(forest)
    sides, flags, gaps = [], [], [0]

    def add(side, flag):
        sides.append(decorate(side))
        flags.append(int(flag))
        gaps.append(0)

    if top:
        add(top, False)
    for node, child in path:
        gaps[-1] += 1
        if len(node[0]) > 1:
            add(node[0] - {child}, True)
        for side in node[1:]:
            add(side, False)
    a = len(sides)
    if a >= 2:
        if gaps[0] and gaps[1]:
            select, extra = flags[:2]
        else:
            select = int(not gaps[0])
            extra = flags[select]
        check(gaps[select] > 0)
        gaps[select] -= 1
        branch = (select, extra)
        start = 2
    else:
        branch = ()
        start = 0
    for i in range(start, a):
        gaps[i] -= flags[i]
    check(min(gaps) >= 0)
    return label, tuple(sides), tuple(gaps), branch, tuple(flags[start:])


def restore(tree):
    label, children, free, branch, optional = tree
    sides = list(map(restore, children))
    gaps = list(free)
    flags = [0]*len(sides)
    if branch:
        select, extra = branch
        gaps[select] += 1
        if gaps[0] and gaps[1]:
            flags[:2] = [select, extra]
        else:
            flags[select] = extra
    for i, bit in enumerate(optional, start=len(branch)):
        gaps[i] += bit
        flags[i] = bit
    top, records = frozenset(), []
    for i, gap in enumerate(gaps):
        records.extend([[] for _ in range(gap)])
        if i < len(sides):
            if records:
                records[-1].append((sides[i], flags[i]))
            else:
                check(i == 0 and not flags[i])
                top = sides[i]
    child = label
    for row in reversed(records):
        marked = frozenset([child])
        if row and row[0][1]:
            marked = marked | row[0][0]
            row = row[1:]
        check(all(not flag for _, flag in row))
        child = (marked,) + tuple(s for s, _ in row)
    return top | {child}


def parameters(tree):
    label, children, gaps, branch, flags = tree
    check(len(gaps) == len(children)+1 and len(branch) == 2*(len(children) >= 2))
    check(len(flags) == len(children)-len(branch))
    check(all(label < c[0] for c in children))
    values = [parameters(child) for child in children]
    return (1 + sum(v[0] for v in values),
            int(bool(branch)) + sum(v[1] for v in values),
            len(gaps) + sum(v[2] for v in values),
            len(flags) + sum(v[3] for v in values),
            sum(gaps) + int(bool(branch)) + sum(flags) + sum(v[4] for v in values))


def set_partitions(n):
    if n == 1:
        yield (frozenset([1]),)
        return
    for p in set_partitions(n-1):
        yield p + (frozenset([n]),)
        for i in range(len(p)):
            yield p[:i] + (p[i] | {n},) + p[i+1:]


def cycle_covers(blocks):
    if not blocks:
        yield ()
        return
    b = blocks[-1]
    for cover in cycle_covers(blocks[:-1]):
        yield cover + ((b,),)
        for i, c in enumerate(cover):
            for j in range(1, len(c)+1):
                yield cover[:i] + (c[:j]+(b,)+c[j:],) + cover[i+1:]


def tree_counts(limit):
    """Compute gamma coefficients independently by growing plane trees."""
    data = {(): 1}
    rows = []
    for j in range(limit):
        row = Counter()
        nxt = Counter()
        for degrees, ways in data.items():
            row[sum(d >= 2 for d in degrees)] += ways
            for i, d in enumerate((0,)*(j+1-len(degrees)) + degrees):
                full = [0]*(j+1-len(degrees)) + list(degrees)
                full[i] = d+1
                nxt[tuple(sorted(k for k in full if k))] += ways*(d+1)
        rows.append(row)
        data = nxt
    return rows


def main(limit=8):
    q = tree_counts(limit)
    total = 0
    for n in range(1, limit+1):
        counts = Counter()
        for blocks in set_partitions(n):
            for cycles in cycle_covers(blocks[1:]):
                blade = (blocks[0], cycles)
                forest = unpack(blade)
                tree = decorate(forest)
                check(pack(restore(tree)) == blade, blade)
                check(restore(tree) == forest)
                size, b, slots, bits, r = parameters(tree)
                j = n-1-len(cycles)
                check((size, slots, bits, r) == (j+1, 2*j+1, j-2*b, len(cycles)))
                counts[j, b] += 1
        expected = Counter()
        for j in range(n):
            r = n-1-j
            for b, c in q[j].items():
                for t in range(min(j-2*b, r-b)+1):
                    expected[j, b] += c*4**b*comb(j-2*b, t)*comb(r-b-t+2*j, 2*j)
        check(counts == expected, n, counts, expected)
        total += sum(counts.values())
        print(n, sum(counts.values()), 'canonical objects passed')
    print('Full round trips and refined counts:', total)


if __name__ == '__main__':
    main(int(argv[1]) if len(argv) > 1 else 8)
