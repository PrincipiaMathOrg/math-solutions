# MathDB 366795 · Simple roots, perfect powers and missing coefficients

[Follow-up questions](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-366795/mathdb-366795-solution.tex) · [Rowland and Sistos Barrón, Conjecture 5.3](https://arxiv.org/pdf/2501.14643v1#page=15)

Write $R_s(M)$ for the minimal eventual constant-coefficient recurrence order of $(s(n)^M)_{n\ge0}$, with $M\ge1$. We follow the September note in interpreting “eventually pseudo-polynomial” as polynomial on each residue class of one fixed period, after a finite prefix.

## Results by follow-up

| Task | Result |
|---|---|
| 2 · Minimum rank | [Bounds and reduction](PowerRanks.pdf#page=9). The minimum is between 3 and 6. It equals 3 if and only if some integer trinomial $a+bX^u+cX^v$ with $0<u<v$, $\gcd(u,v)=1$ and $a^{v-u}c^u/b^v<0$ has a number of missing coefficients in its powers that fails eventual periodicity. The minimum remains open. |
| 3 · Simple roots | [Negative answer](PowerRanks.pdf#page=3). Six simple roots suffice. A second example has eight simple **positive integer** roots. Both detect squares independently of the unknown total number of Krawtchouk zeros. |
| 4 · The rank-four sequence | [Partial answer](BinaryZeros.pdf). An explicit set of exponents of natural density greater than $0.667831$ has only the central zeros and their transposes. The note gives all valuations of the normalized entries in these grids. Other sizes may have additional zeros and are not classified. |
| 5 · Perfect powers | [Construction and proof](PowerRanks.pdf#page=5). For every fixed $d\ge2$ there is an integer sequence with simple positive algebraic-integer roots for which $R_s(M)=(M+1)^{d+1}(2M+1)^2-\mathbf 1_{\{M=k^d\}}$. The correction is exactly one missing base, including at $M=1$. The ranks are not P-recursive. |

[PowerRanks.pdf](PowerRanks.pdf) · [source](PowerRanks.tex) also gives [all seven rank-two lists](PowerRanks.pdf#page=12), [all general rank-three lists](PowerRanks.pdf#page=13) and an eventual affine formula on each parity for arbitrary initial rank when all root ratios are roots of unity. The general rank-two lists and one cancellation example are in the original paper. [An earlier rank-three construction](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S1/Recurrence/RowlandSistosBarronRankSequences.html) already disproves the separate finiteness conjecture by parameter-dependent cancellations. Infinitely many lists here arise even with no cancellation.

The September rank-eight example and a [November rank-six example](https://itsdavis.com/solved-conjectures/docs/rank-six-power-ranks/proof/) use repeated roots. The rank-six bound alone is prior work.

## Uniform estimates on missing coefficients

[MissingCoefficients.pdf](MissingCoefficients.pdf) · [source](MissingCoefficients.tex) proves the sublinear estimate used in Task 2. Fix a set of $s$ possible nonzero complex roots and allow arbitrary multiplicities. Let $B$ be the least common multiple of the orders of root ratios that are roots of unity. Some residue classes modulo $B$ may be absent altogether. Among the remaining classes, **every interval of $T$ indices** within the degree range has at most $O(T^{1-1/(s+1)})$ missing coefficients, uniformly in the multiplicities. The constant depends on the fixed roots.

[Section 7](MissingCoefficients.pdf#page=8) determines the absent classes by finitely many tests of bounded multiplicity differences. [Sections 8–9](MissingCoefficients.pdf#page=9) give leading terms for powers of a fixed polynomial and for sums of the form $\sum_i Y_i P_i(X)$ with independent layer variables. The order $O(n^{2/3})$ for a noncentral binary Krawtchouk row is already available from [Krasikov and Litsyn](https://doi.org/10.1006/jcta.1996.0038).

[BinaryZeros.pdf](BinaryZeros.pdf) · [source](BinaryZeros.tex) uses a different argument with base-two valuations. Its membership test uses $O(\log n)$ digit-sum tests. The lower bound on density includes an explicit tail beyond the finite residue count.

## Reproduce the exact checks

Use Python 3.10 or later, standard library only, from this directory.

```sh
python power_examples.py
python power_grid.py
python support_checks.py
```

* [power_examples.py](power_examples.py) multiplies the literal exponential sums through $M=24$. It checks the binomial sections and small ranks, and expands the perfect-power polynomials in cyclotomic arithmetic with $\sqrt2$ adjoined. Full expansions run through $M=4$ for $d=2$ and $M=3$ for $d=3$. Direct products $A^{M-1}B$ run through $M=12,9$ respectively, including the nontrivial cube at $M=8$.
* [power_grid.py](power_grid.py) reproduces the seven counts in [Section 5](BinaryZeros.pdf#page=6), the rational density bound and the classification on all admitted grids through size 300. It also counts the zeros at all other sizes up to 300 without extrapolation.
* [support_checks.py](support_checks.py) compares forward and backward transfers to direct coefficients, tests the integral solutions and sampled dimensions, checks 3,699 residue examples and expands a three-layer polynomial through $M=22$.

The scripts are finite corroboration. The density certificate uses the explicit finite count and the proved tail bound. Each LaTeX source is standalone and can be compiled with `latexmk -pdf` in a TeX Live installation with New TX and Source Sans Pro. The manuscripts and checks were developed with AI assistance.
