"""Exact small cases for the odd subset-sum theorems. Run without -O."""

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def check():
    a = [1]
    witnesses = {(28, 390): (1231111, 1231409, 1231745),
                 (38, 282): (3098541, 3185895, 3275713),
                 (140, 278): (6081309, 6302880, 6532529)}
    exceptions = {}
    nonpositive = {}
    minima = {}
    count = 0
    for j in range(1, 391):
        w = 2*j-1
        a.extend([0]*w)
        for n in range(j*j, w-1, -1):
            a[n] += a[n-w]
        assert len(a) == j*j+1
        assert a == a[::-1] and sum(a) == 2**j
        for (row, n), triple in witnesses.items():
            if j == row:
                assert tuple(a[n-1:n+2]) == triple
                delta = a[n]**2 - a[n-1]*a[n+1]
                assert delta < 0
                print("witness", j, n, triple, delta)
        lower = 391 if j < 39 else 279
        for n in range(lower, j*j//2+1):
            assert a[n]**2 > a[n-1]*a[n+1], (j, n)
            count += 1
        if j < 3:
            continue
        row = a[j:j*j:j]
        assert len(row) == j-1 and min(row) > 0
        for k in range(2, j-1):
            delta = row[k-1]**2-row[k-2]*row[k]
            if delta <= 0:
                exceptions[j, k] = delta
        gaps = {k: row[k]-row[k-1] for k in range(1, j//2)}
        nonpositive.update({(j, k): d for k, d in gaps.items() if d <= 0})
        if j == 3:
            continue
        low = min(d for d in gaps.values() if d > 0)
        att = [k for k, d in gaps.items() if d == low]
        if att != [1]:
            minima[j] = (low, att)
        assert low == (1 if j == 8 else a[2*j]-a[j])
    assert exceptions == {(6,3):-5, (10,5):0}
    assert nonpositive == {(6,2):-1, (10,4):0}
    assert minima == {7:(2,[1,2]), 8:(1,[3]), 10:(5,[1,2]), 12:(8,[1,5]), 14:(13,[1,6])}
    assert sum(min(200000, j*j//2)-278 for j in range(39, 12001)) == 2312437476
    print("Full coefficient comparisons through row 390:", count)
    print("Sampled nonpositive determinants:", exceptions)
    print("Nonpositive differences:", nonpositive)
    print("Minimum exceptions and ties:", minima)


if __name__ == "__main__":
    check()
