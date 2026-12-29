# MathDB 350721 · The positivity boundary for signed derangements

[Paper](CycleCut.pdf) · [LaTeX](CycleCut.tex) · [Follow-up questions](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-350721/mathdb-350721-solution.tex)

The normalization is that of [Alexandersson and Getachew Kebede, Conjecture 5.2.1](https://ajc.maths.uq.edu.au/pdf/86/ajc_v86_p387.pdf#page=25). A permutation with $c$ cycles has weight $(-1)^{c-1}$. The two sets record **values**, and the minimum allowed cycle length is $2\le k\le n$.

## Results

* [Tasks 2 and 3, pp. 2–3](CycleCut.pdf#page=2). All coefficients are nonnegative exactly when $k=2$ or $n\le 2k+1$. The two positive boundary sizes use an injective splice. At least $n-2k-1$ distinct coefficients are $-1$ in the negative range. The September source already has $(8,3)$. The [November draft](https://mathdb.com/pdf/2611.00054v1) gives the subfamily $k=b=3$.
* [Unsigned support, p. 4](CycleCut.pdf#page=4). The monomials present among the single cycles already give the whole unsigned support for every cutoff. The count is $(3^{n-2}+1)/2$, proving the observation after equation (23) in the journal.
* [Task 5, pp. 5–6](CycleCut.pdf#page=5). A single forest edge describes both the journal involution and the recursive use of [Pei and Zeng's Lemma 3](https://arxiv.org/abs/2206.11236v2). Cutting the edge identifies lost partners and gives an exact residual coefficient formula.
* [Task 4, pp. 7–8](CycleCut.pdf#page=7). At $(14,3)$ the coefficient of $Z^{14}$ after **all** variables have been identified with $Z$ is $-40$. No identification of variables restores positivity uniformly in $n,k$. The two-variable specialization first fails there with coefficients $-1460$ and $-1162$. A separate graph criterion detects when a monomial of degree $n$ stays isolated.
* [Fixed rows, pp. 9–13](CycleCut.pdf#page=9). For fixed $k\ge3$ and $q\ge1$, the row $[Y^{n-q}]B_{n,k}(X,Y)$ is polynomial in $n$ once $n>(k-1)q$. In degree $n$ the coefficient with fixed $X$-exponent $r$ is eventually positive for $r\le k$ and negative for $r>k$. For each fixed cutoff $k\ge3$ the largest magnitude of a negative individual coefficient eventually exceeds every fixed power of $n$.
* [A positive projection, p. 14](CycleCut.pdf#page=14). Setting $x_i=1$ retains coefficientwise positivity and monotonicity in the cutoff, keeping all $y_i$ distinct.
* [Exact bivariate thresholds, p. 15](CycleCut.pdf#page=15). For $k=3,4$ there are negative bivariate coefficients exactly from $n=14,23$ respectively. For larger fixed cutoffs the paper proves eventual failure without identifying the first size.

## Reproduce the exact checks

Use Python 3.10 or newer with the standard library. The commands run from this directory.

```sh
python cycle_queue.py census.csv
python cycle_tails.py
python cycle_checks.py
```

[cycle_queue.py](cycle_queue.py) recomputes all 91 bivariate polynomials through size 14, with and without the two-long-path cancellation. It compares to direct inversion signs through size 8, to the scalar cycle formula, and to [census.csv](census.csv) in degree $n$.

[cycle_tails.py](cycle_tails.py) uses the proven degree bound for the Newton certificates. It prints each finite difference and the intermediate values at cutoff four. [cycle_checks.py](cycle_checks.py) checks the two involutions and residual formula on all derangements through size 9, all balanced splices through size 11, and 961 instances of the six-row family. For a smaller smoke test use `python cycle_checks.py --through 7 --boundary 8`.

To rebuild the independent degree-$n$ histogram from [cycle_count.cpp](cycle_count.cpp) with GCC or Clang, use

```sh
g++ -std=c++17 -O3 cycle_count.cpp -o cycle_count
./cycle_count > rebuilt.csv
python cycle_queue.py rebuilt.csv
```

The separate recursion constructs all 137,811,817 degree-14 derangements before filtering by cycle lengths. At cutoff three it counts 27,644,437, 42,822,463, 16,496,722 and 1,318,736 words with one to four cycles. Their alternating sum is $-40$.

All scripts deal with exact finite statements. The proof of the all-parameter results is in the paper. The note and its checkers were developed with AI assistance.
