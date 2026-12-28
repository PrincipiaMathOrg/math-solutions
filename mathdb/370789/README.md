# MathDB 370789 · Signed errors, square dilations and higher roots

[The archived solution](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-370789/mathdb-370789-solution.tex) settles the four limits in [Chamberland and Dilcher, Conjecture 7.5](https://arxiv.org/abs/2510.04387v1). [PR 18](https://github.com/PrincipiaMathOrg/math-solutions/pull/18) supplies formal proofs of the limits. [Fibres, pp. 11–20](https://github.com/osvo/math-solutions/blob/86fd0394a869532f52566ac1a6504a9b2eea1cb8/mathdb/370786/Fibres.pdf#page=11) addresses Task 2.

## Where to start

The direct answers to **Tasks 3–5** are in two papers. The others give quantitative results about the distributions and extreme values in Task 3.

| Question | Result and location |
| --- | --- |
| 3 · How does the signed error behave in each residue class? | [Rays, pp. 4–6 and 31–40](Rays.pdf#page=4) gives all finite limits at the square-root scale, the limiting distribution for uniform sampling and the distinction between the two. |
| 4 · Can either of the two terms dominate? | [Rays, p. 41](Rays.pdf#page=41) gives an obstruction for the raw discrepancy, infinite families in both regimes after extracting the contribution of squares, and all finite limiting ratios on odd squares. |
| 5 · What survives for higher roots? | [HigherRoots, pp. 3–14](HigherRoots.pdf#page=3) gives a homogeneous extension with an explicit residue-class term and a third term involving the zeta function. Two bounds separate that term even for cubes. |
| How do large errors in interval counts arise? | [HigherRoots, Theorems 1, 8 and 9](HigherRoots.pdf#page=2) determine the maximizing windows of power residues for all sufficiently large sizes, then count and rank the nearby windows. |
| How concentrated are samples on square dilations? | [Concentration](Concentration.pdf) gives sharp small-ball and collision asymptotics for functions of prime factors. [Section 7](Concentration.pdf#page=33) includes the application to class sums. |
| How often is the normalized error close to its upper endpoint? | [Peaks, Theorems 1–5](Peaks.pdf#page=2) separates the baseline family in each class and counts the other candidates on both sides of the critical scale. |
| What governs the rarest candidates? | [PrimeTails](PrimeTails.pdf) proves unconditional logarithmic estimates for both tails of quadratic Dirichlet values at prime arguments. [Peaks, Sections 5–6](Peaks.pdf#page=21) applies this estimate. |
| Do higher moments determine the first? | [Observations](Observations.pdf) treats the joint limit of the first and higher Bernoulli sums, finite and infinite data, and robust prediction with one noisy measurement. |

### Three distinctions

* For $s=N\bmod 4$, write $E(N)=f(N)-(1-s)N/8$ in the notation of the archived solution. The finite limits of $E(N)/\sqrt N$ fill a half-line ending at $1/8$, $1/4$, $1/(4\sqrt{2})$ or $1/(12\sqrt{3})$ in order of $s$. Only $N=4$ and $N=3$ attain their respective upper bounds. With uniform sampling in each class, the limiting law assigns zero mass to the positive half-line.
* For primes in either odd class modulo four and intervals of length at least $P^\theta$ within $[P/2,2P]$, with fixed $\theta>7/12$, the negative logarithms of the two tail probabilities in *PrimeTails* are both asymptotic to $\exp(t-A_0)/t$ as $t$ and $\log\log P-t$ tend to infinity. A stronger estimate for $\theta>32/37$ gives an expansion in a specified subrange. The comparison concerns logarithms. It does not give an asymptotic ratio of probabilities.
* In the limiting experiment of *Observations*, every finite list of higher orders leaves a conditional law equivalent to Lebesgue measure on the positive axis almost surely. Every infinite set of orders determines the first coordinate almost surely. With one noisy observation at a growing order the two parities can have different sharp error rates. [Theorem 9](Observations.pdf#page=36) classifies all fixed progressions under the precision condition on [page 5](Observations.pdf#page=5).

## Formal proofs

The two modules use separate toolchains. In each directory start with the specified Mathlib and its dependencies already on `LEAN_PATH`. The examples are POSIX shell commands. The audits print the axiom dependencies. All 57 public theorems in the two new modules use subsets of `propext`, `Classical.choice` and `Quot.sound`. Each listed proof module passed kernel replay with `leanchecker`.

### Integer powers

[HigherRoots.lean](HigherRoots.lean) uses Lean 4.31.0 and [Mathlib fabf563](https://github.com/leanprover-community/mathlib4/tree/fabf563a7c95a166b8d7b6efca11c8b4dc9d911f). In namespace `HigherRoots`, `higher_root_exact` proves the count by rows and columns for every positive integer degree and positive scale. The two transfer theorems compare the counts in residue classes with the correct convention for exact endpoints. [AuditHigherRoots.lean](AuditHigherRoots.lean) checks nine public theorems.

```sh
set -e
export LEAN_PATH=".:${LEAN_PATH}"
lean -DautoImplicit=false -o HigherRoots.olean HigherRoots.lean
lean -DautoImplicit=false AuditHigherRoots.lean
leanchecker HigherRoots
```

### Class sums and the four bounds

[Ray.lean](Ray.lean) uses Lean 4.34.1 and [Mathlib d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). It uses [Sil’s proof of the complete-residue formula](https://math.stackexchange.com/a/5141323) and the finite floor-sum reduction from [PR 17](https://github.com/PrincipiaMathOrg/math-solutions/pull/17). Place the following four files in a fresh directory alongside `Ray.lean` and [AuditRay.lean](AuditRay.lean).

1. Sil’s unmodified [Proof.lean](https://github.com/TheSil/mse_4654032/blob/53060445304b883229d9d3bf3dd05d8b14dfd972/Proof.lean), SHA-256 `c49362721a70e507656b1b48445c18b8d9994d1a316683905578a8652fdfa422`. The upstream project specifies Lean 4.34.0. The verification here rebuilt that source with 4.34.1.
2. [Problem357173Pair.lean](https://github.com/osvo/math-solutions/blob/dcc58d55f3cf238700bd496d03c13600c0abd67a/mathdb/357173/Problem357173Pair.lean)
3. [Problem357173Reduction.lean](https://github.com/osvo/math-solutions/blob/dcc58d55f3cf238700bd496d03c13600c0abd67a/mathdb/357173/Problem357173Reduction.lean)
4. [GarciaClass.lean](https://github.com/osvo/math-solutions/blob/dcc58d55f3cf238700bd496d03c13600c0abd67a/mathdb/357173/GarciaClass.lean)

```sh
set -e
export LEAN_PATH=".:${LEAN_PATH}"
for module in Proof Problem357173Pair Problem357173Reduction GarciaClass Ray
do
  lean -DautoImplicit=false -o "$module.olean" "$module.lean"
done
lean -DautoImplicit=false AuditRay.lean
for module in Proof Problem357173Pair Problem357173Reduction GarciaClass Ray
do
  leanchecker "$module"
done
```

The namespace is `Principia.MathDB.Problem357173`. In [Rays, p. 55](Rays.pdf#page=55), the table matches statements with declarations, including `rayZ_eq_iff`, `rayZ_closed`, `rayError_exact` and the four equality or strictness results. The weight in the imported `classSum` is $h/w$. The new `rayH` uses $2h/w$ as in the paper. The audit covers all 48 public theorems in `Ray.lean`.

The asymptotic estimates, constructions showing sharpness, probability laws and prediction results have written proofs. No Comparator result is claimed.

## Reproducible checks

Run from this directory with Python 3.10 or later and its standard library. The last two commands emit the TikZ coordinates used in the two opening figures.

```sh
python -X utf8 check_higher_roots.py
python -X utf8 check_transfer.py
python -X utf8 check_windows.py --large
python -X utf8 check_rays.py
python -X utf8 check_cones.py
python -X utf8 check_natural.py
python -X utf8 check_peaks.py
python -X utf8 check_prime_tails.py
python -X utf8 check_observations.py
python -X utf8 check_prediction.py
python -X utf8 check_progressions.py
python -X utf8 check_windows.py --figure
python -X utf8 check_rays.py --figure
```

* [Row and column counts](check_higher_roots.py), [class transfer](check_transfer.py) and [window search](check_windows.py) reproduce the checks on [pp. 26–27](HigherRoots.pdf#page=26). The window search includes a case at size 2,000 where the eventual formula still fails.
* [Direct floor counts and recurrences](check_rays.py), [matrix ranks](check_cones.py) and [finite probabilities](check_natural.py) reproduce [Rays, p. 56](Rays.pdf#page=56). The last program also tests the conditioning identity used in *Concentration*.
* [Endpoint candidates](check_peaks.py) and [finite Euler products](check_prime_tails.py) test identities and counts in the two tail papers. The numerical quadrature illustrates the first coefficients of the expansion.
* [Noisy decoding](check_observations.py), [prediction](check_prediction.py) and [progression tests](check_progressions.py) check coefficients, local signs and pairs in which one sign vector agrees through a cutoff while a coefficient for the other sign changes.

The integer and rational comparisons are exact. The decimal approximations and plotted coordinates are numerical. The programs do not establish any limit by finite testing.

The TeX sources are self-contained, including the figures. Use `latexmk -pdf` on [Rays.tex](Rays.tex), [HigherRoots.tex](HigherRoots.tex), [Concentration.tex](Concentration.tex), [PrimeTails.tex](PrimeTails.tex), [Peaks.tex](Peaks.tex) and [Observations.tex](Observations.tex). These papers, programs and formal proofs were developed with AI assistance.
