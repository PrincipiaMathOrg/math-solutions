"""Finite checks for Gaussian products with independent shifts (MathDB 358005).

Run from this directory with python verify_gaussian.py
Uses exact integer arithmetic and Python 3.11+ standard library only.
These bounded checks do not constitute a proof of the universal claims.
"""

from functools import lru_cache
from itertools import combinations

WORD_LIMIT = 6
POLY_LIMIT = 16


def check(condition, context):
    if not condition:
        raise AssertionError(context)


def words(n, r):
    if not 0 <= r <= n:
        return
    for places in combinations(range(n), r):
        selected = set(places)
        yield tuple(int(p in selected) for p in range(n))


def rc(word):
    """Reverse-complement, preserving the number of 01 pairs."""
    return tuple(1 - bit for bit in reversed(word))


def weight(word):
    zeros = result = 0
    for bit in word:
        if bit:
            result += zeros
        else:
            zeros += 1
    return result


def encode(k_word, whole_word, n, m, k, t):
    """Product pair -> (j,i,tag,i-block,r-word,s-word).

    n is the first factor's upper index, m the other block's length.
    For the positive product (n,m)=(a,b); negative has (b,a).
    """
    check(len(k_word) == n and sum(k_word) == k, ("encode k", n, k))
    check(len(whole_word) == n + m and sum(whole_word) == m - t,
          ("encode whole", n, m, t))
    reversed_whole = rc(whole_word)
    first, s_word = reversed_whole[:n], reversed_whole[n:]
    j = n - sum(first)
    check(sum(s_word) == t + j, ("split", n, m, k, t, j))
    j_word = rc(first)
    i_word, suffix = j_word[:k], j_word[k:]
    i = sum(i_word)
    output = []
    tags = []
    zeros = iter(suffix)
    for bit in k_word:
        if bit:
            output.append(1)
            tags.append(1)  # Old one.
        else:
            promoted = next(zeros)
            output.append(promoted)
            if promoted:
                tags.append(0)
    check(next(zeros, None) is None, ("suffix length", n, k))
    r_word = tuple(output)
    tag = tuple(tags)
    r = k + j - i
    check(sum(r_word) == r and len(tag) == r and sum(tag) == k,
          ("merge", n, m, k, t, j, i))
    data = (j, i, tag, i_word, r_word, s_word)
    exponent = j * (t + j) + (k - i) * (j - i)
    rhs_weight = exponent + weight(tag) + weight(i_word) + weight(r_word) + weight(s_word)
    check(weight(k_word) + weight(whole_word) == rhs_weight,
          ("encoding weight", n, m, k, t, data))
    return data


def decode(data, n, m, k, t):
    """Inverse of encode on valid data."""
    j, i, tag, i_word, r_word, s_word = data
    r = k + j - i
    check(0 <= i <= min(k, j) and len(i_word) == k and sum(i_word) == i,
          ("decode i", data))
    check(len(r_word) == n and sum(r_word) == r and len(s_word) == m
          and sum(s_word) == t + j and len(tag) == r and sum(tag) == k,
          ("decode dimensions", data))
    k_word = []
    suffix = []
    tag_pos = 0
    for bit in r_word:
        if bit:
            old = tag[tag_pos]
            tag_pos += 1
            k_word.append(old)
            if not old:
                suffix.append(1)
        else:
            k_word.append(0)
            suffix.append(0)
    j_word = i_word + tuple(suffix)
    check(len(j_word) == n and sum(j_word) == j and len(k_word) == n,
          ("decode merge", data))
    whole_word = rc(rc(j_word) + s_word)
    check(sum(whole_word) == m - t, ("decode whole", data))
    return tuple(k_word), whole_word


def first_threshold(first, second, difference):
    """First h where the prefix-one-count difference reaches difference."""
    running = 0
    if difference == 0:
        return 0
    for h in range(1, min(len(first), len(second)) + 1):
        running += first[h - 1] - second[h - 1]
        if running == difference:
            return h
    return None


def swap_at_threshold(first, second, difference):
    """Swap first h positions at the earliest signed-count threshold."""
    h = first_threshold(first, second, difference)
    if h is not None:
        return second[:h] + first[h:], first[:h] + second[h:], h
    return None


def negative_to_positive(data, a, b, k, t):
    j, i, tag, i_word, b_r_word, a_s_word = data
    r, s = k + j - i, t + j
    check(s >= r, ("negative range", a, b, k, t, data))
    swapped = swap_at_threshold(a_s_word, b_r_word, s - r)
    check(swapped is not None, ("missing negative threshold", data))
    a_r_word, b_s_word, _ = swapped
    check(sum(a_r_word) == r and sum(b_s_word) == s, ("swap counts", data))
    check(weight(a_s_word) + weight(b_r_word) ==
          weight(a_r_word) + weight(b_s_word), ("swap weight", data))
    return j, i, tag, i_word, a_r_word, b_s_word


def positive_to_negative_or_none(data, a, b, k, t):
    j, i, tag, i_word, a_r_word, b_s_word = data
    r, s = k + j - i, t + j
    # The inverse threshold has the opposite signed-count order.
    h = first_threshold(b_s_word, a_r_word, s - r)
    if h is None:
        return None
    a_s_word = b_s_word[:h] + a_r_word[h:]
    b_r_word = a_r_word[:h] + b_s_word[h:]
    check(sum(a_s_word) == s and sum(b_r_word) == r,
          ("inverse swap counts", data))
    return j, i, tag, i_word, b_r_word, a_s_word


def check_words():
    totals = dict(parameter_sets=0, positive_pairs=0, negative_pairs=0,
                  image_pairs=0, unused_pairs=0)
    for b in range(1, WORD_LIMIT + 1):
        for a in range(b):
            for t in range(a + 1):
                for k in range(t + 1):
                    totals["parameter_sets"] += 1
                    positive = {}
                    for left in words(a, k):
                        for right in words(a + b, b - t):
                            data = encode(left, right, a, b, k, t)
                            check(data not in positive, ("positive collision", a, b, k, t, data))
                            positive[data] = (left, right)
                            check(decode(data, a, b, k, t) == (left, right),
                                  ("positive decode", a, b, k, t, data))
                    image = {}
                    for left in words(b, k):
                        for right in words(a + b, a - t):
                            data = encode(left, right, b, a, k, t)
                            mapped = negative_to_positive(data, a, b, k, t)
                            check(mapped in positive, ("image outside positive", a, b, k, t, mapped))
                            check(mapped not in image, ("injection collision", a, b, k, t, mapped))
                            check(decode(data, b, a, k, t) == (left, right),
                                  ("negative decode", a, b, k, t, data))
                            check(positive_to_negative_or_none(mapped, a, b, k, t) == data,
                                  ("partial inverse", a, b, k, t, data))
                            check(weight(left) + weight(right) ==
                                  sum(map(weight, positive[mapped])),
                                  ("product weight", a, b, k, t, data))
                            image[mapped] = data
                    unused = 0
                    for data in positive:
                        inverse = positive_to_negative_or_none(data, a, b, k, t)
                        check((inverse is not None) == (data in image),
                              ("unused characterization", a, b, k, t, data))
                        if inverse is None:
                            unused += 1
                        else:
                            check(negative_to_positive(inverse, a, b, k, t) == data,
                                  ("round trip", a, b, k, t, data))
                    totals["positive_pairs"] += len(positive)
                    totals["negative_pairs"] += len(image)
                    totals["image_pairs"] += len(image)
                    totals["unused_pairs"] += unused
    return totals


def trim(poly):
    poly = list(poly)
    while len(poly) > 1 and poly[-1] == 0:
        poly.pop()
    return tuple(poly)


def add(p, q, sign=1):
    out = [0] * max(len(p), len(q))
    for degree, coefficient in enumerate(p):
        out[degree] += coefficient
    for degree, coefficient in enumerate(q):
        out[degree] += sign * coefficient
    return trim(out)


def mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q):
                out[i + j] += x * y
    return trim(out)


@lru_cache(None)
def gaussian(n, r):
    if r < 0 or r > n:
        return (0,)
    if r == 0 or r == n:
        return (1,)
    # B(n,r) = B(n-1,r-1) + q^r B(n-1,r).
    return add(gaussian(n - 1, r - 1), (0,) * r + gaussian(n - 1, r))


def coefficient(poly, d):
    return poly[d] if 0 <= d < len(poly) else 0


@lru_cache(None)
def minor(a, b, r, s):
    return add(mul(gaussian(a, r), gaussian(b, s)),
               mul(gaussian(a, s), gaussian(b, r)), -1)


def check_polynomials():
    totals = dict(parameter_sets=0, original_sets=0, nonnegative_sets=0,
                  negative_witnesses=0, positive_support_sets=0,
                  interval_summands=0, coefficient_bounds=0)
    for b in range(1, POLY_LIMIT + 1):
        for a in range(b):
            n = a + b
            for t in range(a + 1):
                for k in range(a + 1):
                    totals["parameter_sets"] += 1
                    product1 = mul(gaussian(a, k), gaussian(n, b - t))
                    product2 = mul(gaussian(b, k), gaussian(n, a - t))
                    diff = add(product1, product2, -1)
                    is_nonnegative = all(x >= 0 for x in diff)
                    check(is_nonnegative == (k <= t), ("iff", a, b, k, t, diff))
                    totals["nonnegative_sets"] += is_nonnegative
                    if t == k:
                        totals["original_sets"] += 1
                    if k > t:
                        witness = a - k + 1
                        check(coefficient(diff, witness) == -1,
                              ("negative witness", a, b, k, t, witness, diff))
                        totals["negative_witnesses"] += 1
                        continue
                    if k == t == 0:
                        check(diff == (0,), ("zero case", a, b))
                        continue
                    lo = a + 1 if k == t else a - t + 1
                    hi = k * (a - k) + (b - t) * (a + t)
                    check(lo <= hi and len(diff) == hi + 1 and
                          all(coefficient(diff, d) == 0 for d in range(lo)) and
                          all(coefficient(diff, d) > 0 for d in range(lo, hi + 1)) and
                          diff[lo] == diff[hi] == 1,
                          ("support", a, b, k, t, lo, hi, diff))
                    totals["positive_support_sets"] += 1
                    bounds = [0] * (hi + 1)
                    expansion = (0,)
                    for j in range(min(a, b - t) + 1):
                        for i in range(min(k, j) + 1):
                            r, s = k + j - i, t + j
                            if r > a or s > b or s <= r:
                                continue
                            e = j * s + (k - i) * (j - i)
                            delta = max(0, a - s + 1)
                            h = r * (a - r) + s * (b - s)
                            low = e + delta
                            upper = e + k * (r - k) + i * (k - i) + h
                            check(low <= upper <= hi,
                                  ("summand interval", a, b, k, t, j, i, low, upper, hi))
                            delta_poly = minor(a, b, r, s)
                            check(len(delta_poly) == h + 1 and
                                  all(coefficient(delta_poly, d) == 0
                                      for d in range(delta)) and
                                  all(coefficient(delta_poly, d) > 0
                                      for d in range(delta, h + 1)) and
                                  delta_poly[delta] == delta_poly[h] == 1,
                                  ("minor support", a, b, r, s, delta, h, delta_poly))
                            term = (0,) * e + mul(
                                mul(gaussian(r, k), gaussian(k, i)), delta_poly)
                            check(len(term) == upper + 1 and
                                  all(coefficient(term, d) == 0
                                      for d in range(low)) and
                                  all(coefficient(term, d) > 0
                                      for d in range(low, upper + 1)) and
                                  term[low] == term[upper] == 1,
                                  ("term support", a, b, k, t, j, i, low, upper))
                            expansion = add(expansion, term)
                            for d in range(low, upper + 1):
                                bounds[d] += 1
                            totals["interval_summands"] += 1
                    check(expansion == diff,
                          ("shifted expansion", a, b, k, t, expansion, diff))
                    for d, bound in enumerate(bounds):
                        check(coefficient(diff, d) >= bound,
                              ("indicator lower bound", a, b, k, t, d,
                               coefficient(diff, d), bound))
                        totals["coefficient_bounds"] += 1
    return totals


def main():
    print("Gaussian products with independent shifts, MathDB 358005")
    print(f"Word injection: 0 <= k <= t <= a < b <= {WORD_LIMIT}")
    for name, count in check_words().items():
        print(f"  {name}: {count}")
    print(f"Exact Gaussian polynomials: 0 <= k,t <= a < b <= {POLY_LIMIT}")
    for name, count in check_polynomials().items():
        print(f"  {name}: {count}")
    print("All finite checks passed. See Gaussian.tex for the general arguments.")


if __name__ == "__main__":
    main()
