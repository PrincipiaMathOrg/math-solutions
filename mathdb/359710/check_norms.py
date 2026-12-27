"""Exact checks for the ordinary-norm perimeter note (Python 3.10+).

Run: python check_norms.py
Standard library only. Do not use -O: assertions are the checks.

Finite rational identities are checked for beta=0,1,2. The crossing law
is checked by an independent first-crossing tree, including geometric
survival tails. No finite computation establishes an asymptotic theorem.
"""

from collections import defaultdict
from fractions import Fraction as F
from math import comb

if not __debug__:
    raise RuntimeError("Run without -O; this verifier uses assert")


def part_weight(partition, beta):
    result = F(1)
    for part in partition:
        result *= F(1, part**beta)
    return result


def perimeter_partitions(n):
    """Enumerate each nonempty perimeter-n partition once."""
    out = []

    def finish(prefix, last, remaining):
        if remaining == 0:
            out.append(tuple(prefix))
            return
        for part in range(1, last+1):
            finish(prefix+[part], part, remaining-1)

    for largest in range(1, n+1):
        finish([largest], largest, n-largest)
    assert len(out) == 2**(n-1)
    return out


def perimeter_from_generating_function(beta, limit):
    """[z^n] sum_{k>=1}q_k z^k prod_{j<=k}(1-q_j z)^-1."""
    h = [F(1)]+[F(0)]*limit
    result = [F(0)]*(limit+1)
    for k in range(1, limit+1):
        q = F(1, k**beta)
        for r in range(1, limit+1):
            h[r] += q*h[r-1]
        for n in range(k, limit+1):
            result[n] += q*h[n-k]
    return result


def pad_probability(beta, n):
    """Independent finite occupation enumeration of K+T_n<=n+1."""
    total = F(0)

    def visit(j, count, largest, mass):
        nonlocal total
        if j > n:
            if largest+count <= n+1:
                total += mass
            return
        q = F(1, j**beta)
        factor = 1-q
        # Every omitted branch has count>n-1 and hence fails the event.
        for copies in range(n-count):
            visit(j+1, count+copies, j if copies else largest,
                  mass*factor)
            factor *= q

    visit(2, 0, 1, F(1))
    return total


def geometric_count_tail(beta, k, cutoff):
    """P(sum_{j=2}^k Y_j > cutoff), with exact finite CDF."""
    dist = [F(1)]+[F(0)]*cutoff
    for j in range(2, k+1):
        q = F(1, j**beta)
        updated = [F(0)]*(cutoff+1)
        for prior in range(cutoff+1):
            factor = 1-q
            for copies in range(cutoff-prior+1):
                updated[prior+copies] += dist[prior]*factor
                factor *= q
        dist = updated
    return 1-sum(dist)


def check_pad_and_reject(beta, n, total_weight):
    assert beta > 0
    C = [F(0), F(1)]
    for k in range(2, n+1):
        C.append(C[-1]/(1-F(1, k**beta)))
    if beta == 1:
        assert C[n] == n
    if beta == 2:
        assert C[n] == F(2*n, n+1)
    assert total_weight/C[n] == pad_probability(beta, n)
    rejected = sum(F(1, k**beta)*C[k]
                   *geometric_count_tail(beta, k, n-k)
                   for k in range(1, n+1))
    assert C[n]-total_weight == rejected


def crossing_law(beta, n, t):
    """Integrate the first-crossing geometric tree, including tails."""
    assert 0 < t < 1
    output = defaultdict(F)
    output[(1,)*n] += t**(n-1)  # P(D>=n-1), including kappa=1

    def emit(k, d, earlier, last_copies, mass):
        parts = [k]*(last_copies+1)
        for j, copies in sorted(earlier.items(), reverse=True):
            parts.extend([j]*copies)
        parts.extend([1]*d)
        key = tuple(parts)
        assert key[0]+len(key)-1 == n
        output[key] += mass

    def walk(k, d, count, earlier, prefix_mass):
        assert k <= n
        # V_(k-1)<n implies this required survival count is nonnegative.
        needed = n-k-d-count
        assert needed >= 0
        q = F(1, k**beta)
        tq = t*q
        # First crossing at k iff X_k>=needed. Sum that entire tail.
        emit(k, d, earlier, needed, prefix_mass*tq**needed)
        # X_k<needed does not cross. Recurse on each exact value.
        for copies in range(needed):
            next_earlier = dict(earlier)
            if copies:
                next_earlier[k] = copies
            walk(k+1, d, count+copies, next_earlier,
                 prefix_mass*(1-tq)*tq**copies)

    for d in range(n-1):
        walk(2, d, 0, {}, (1-t)*t**d)
    assert sum(output.values()) == 1
    return dict(output)


def crossing_correction(beta, n, t, largest):
    H = F(1)
    for j in range(2, largest+1):
        H /= 1-t*F(1, j**beta)
    qk = F(1, largest**beta)
    return H*t**(largest-n)*qk*(1-t*qk)/(1-t)


def integral_beta_coefficients(limit):
    """Expand z integral_0^1 (1-x)^(-z)/(1-zx) dx independently.

    [z^n] is a rational alternating sum after expanding x^s and
    integrating v^j(-log v)^r/r! over (0,1).
    """
    coeff = [F(0)]*(limit+1)
    for n in range(1, limit+1):
        value = F(0)
        for s in range(n):
            r = n-1-s
            value += sum(F((-1)**j*comb(s, j), (j+1)**(r+1))
                         for j in range(s+1))
        coeff[n] = value
    return coeff


def main():
    small_limit = 10
    for beta in (0, 1, 2):
        gf = perimeter_from_generating_function(beta, small_limit)
        for n in range(1, small_limit+1):
            direct = {p: part_weight(p, beta) for p in perimeter_partitions(n)}
            total = sum(direct.values())
            assert gf[n] == total
            if beta == 0:
                assert total == 2**(n-1)
            else:
                check_pad_and_reject(beta, n, total)
            for t in (F(1, 3), F(2, 3), F(3, 5)):
                law = crossing_law(beta, n, t)
                assert set(law) == set(direct)
                for partition, mass in law.items():
                    k = partition[0]
                    assert mass*crossing_correction(beta, n, t, k) == direct[partition]
        print(f"beta={beta}: exact perimeter weights, first-crossing laws, normalization")

    integral = integral_beta_coefficients(45)
    gf = perimeter_from_generating_function(1, 45)
    assert integral[1:] == gf[1:]
    print("beta=1: 45 beta-integral coefficients match the independent product")
    print("All finite norm checks passed; no asymptotic claim is tested.")


if __name__ == "__main__":
    main()
