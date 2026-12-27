# MathDB 357173 · Garcia’s paired floor sum

[Garcia, Conjecture 6.6](https://arxiv.org/abs/2301.02951v1) concerns a quotient of two square-root sums by a quadratic main term. [Principia’s archived proof](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-357173/mathdb-357173-solution.tex) already proves convergence to 1/3 for all integers n ≥ 4. The two papers address its four follow-up tasks.

| Question | Result |
| --- | --- |
| 2 · Sharp linear coefficient | [Paired, pp. 1–7](Paired.pdf) proves that the admissible constants are precisely c > 1/2. The coefficient 1/2 fails even with an arbitrary bounded additive term and even on prime moduli. |
| 3 · Residue classes | For r = n mod 4, (A − D/3)/n tends to −r/6, both for unrestricted q = 4n − 1 and for prime q. The exact identity on [page 1](Paired.pdf#page=1) includes the endpoint correction for square factors. |
| 4 · Smaller remainder | [Paired, pp. 8–18](Paired.pdf#page=8) gives a uniform comparison, the sharp logarithmic maximal order, joint counting laws for the radical, square part and remainder, and a large deviation principle for prime factors by size and multiplicity. |
| 5 · Moving modulus and radicals | [Rounded, pp. 1–7](Rounded.pdf) gives the limit 4/(3c), a finite inequality with explicit constants and a uniform second-order expansion. The modulus can be real. The error in the numerator is O_ε(n^(1/2+ε)) after the displayed terms, with a sharp exponent. |

## Two papers

* [Class numbers and two square-root sums](Paired.pdf) · [TeX](Paired.tex). The class-number identity extends the prime case of Garcia’s Corollary 6.2. [Section 7](Paired.pdf#page=19) also gives the quarter sum for every positive modulus and treats Conjectures 7.1–7.5 of [Chamberland and Dilcher, v1](https://arxiv.org/abs/2510.04387v1). In (7.1) the inner sign needs reversing, already visible at N = 15. In (7.14) the numerator corresponding to the last slope is f(4n+3).
* [Rounding two moving square roots](Rounded.pdf) · [TeX](Rounded.tex). The second-order term depends on the actual ratio p/n and on the phase {n²/p}. [Sections 4–5](Rounded.pdf#page=7) classify attainable empirical laws, including the minimum width needed for a given law. [Sections 6–9](Rounded.pdf#page=16) distinguish prime choices for every large index in wider windows from choices on a set of density one in narrower windows. The interval endpoints 0 and 1 are kept distinct.

## Lean verification

The three principal declarations are `paired_class_formula`, `paired_strict` and `quarter_class_formula` in namespace `Principia.MathDB.Problem357173`. They use natural-number square roots and division to represent the individual floors. The Lean quantity `classSum` equals H/2 in the paper. The proofs of growth, optimality, distribution and counting in the papers are mathematical arguments on paper.

### Finite reductions on the repository toolchain

[Problem357173Pair.lean](Problem357173Pair.lean) proves the finite identities and counts exact endpoints. [Problem357173Reduction.lean](Problem357173Reduction.lean) reduces both class-number identities to an explicit formula for the complete quadratic-residue sum. This step has a hypothesis for that formula.

The checks used Lean 4.31.0 with [Mathlib fabf563](https://github.com/leanprover-community/mathlib4/tree/fabf563a7c95a166b8d7b6efca11c8b4dc9d911f). Run in a clean directory with the two sources and [AuditReduction.lean](AuditReduction.lean), under a toolchain environment with the indicated Mathlib and its dependencies on `LEAN_PATH`. Include the working directory itself in that path. The examples below use a POSIX shell.

```sh
export LEAN_PATH=".:${LEAN_PATH}"
lean -DautoImplicit=false -o Problem357173Pair.olean Problem357173Pair.lean
lean -DautoImplicit=false -o Problem357173Reduction.olean Problem357173Reduction.lean
lean -DautoImplicit=false AuditReduction.lean
leanchecker Problem357173Pair
leanchecker Problem357173Reduction
```

### Unconditional formulas in a separate Lean environment

[GarciaClass.lean](GarciaClass.lean) discharges the complete-residue hypothesis using Sil’s [answer on Math Stack Exchange](https://math.stackexchange.com/a/5141323) and its [independent Lean proof](https://github.com/TheSil/mse_4654032/tree/53060445304b883229d9d3bf3dd05d8b14dfd972). The imported result is `SquareResidue.closed_formula`. No primality, squarefreeness or conjectural class-number assumption occurs in the final declarations.

Use a new directory and Lean 4.34.1 with [Mathlib d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). Sil’s repository specifies 4.34.0. The checks reported here rebuild its unmodified [Proof.lean](https://github.com/TheSil/mse_4654032/blob/53060445304b883229d9d3bf3dd05d8b14dfd972/Proof.lean) under 4.34.1. Obtain that file from the pinned revision and place it beside the two reduction sources, [GarciaClass.lean](GarciaClass.lean) and [AuditGarcia.lean](AuditGarcia.lean). The external source is not redistributed here.

The SHA-256 of the external file used was `c49362721a70e507656b1b48445c18b8d9994d1a316683905578a8652fdfa422`.

```sh
export LEAN_PATH=".:${LEAN_PATH}"
for module in Proof Problem357173Pair Problem357173Reduction GarciaClass
do
  lean -DautoImplicit=false -o "$module.olean" "$module.lean" || exit 1
done
lean -DautoImplicit=false AuditGarcia.lean
for module in Proof Problem357173Pair Problem357173Reduction GarciaClass
do
  leanchecker "$module" || exit 1
done
```

The audit files print the exact theorem statements and axiom dependencies. The final declarations report only `propext`, `Classical.choice` and `Quot.sound`. The replay checks each named module with its imports using Lean’s kernel. No Comparator result is claimed.

## Exact checks and figures

Use Python 3.10 or later with the standard library.

```sh
python check_square_sums.py --bound 12000
python check_rounded.py
```

* [check_square_sums.py](check_square_sums.py) independently enumerates primitive reduced positive definite forms. It compares complete residues and quarter sums through N = 12,000, then checks paired sums, endpoints and the relation to the [jump count](https://github.com/osvo/math-solutions/blob/b9682e3e51faf28fe457ed701c16d2a2186018fc/mathdb/357172/Jumps.pdf) through n = 3,000.
* [check_rounded.py](check_rounded.py) checks the finite inequalities for 1,998 parameter choices using exact arithmetic. It also enumerates the 2,219 exceptional upper crossings through n = 100,000 for c = 2 and w = √2. These checks test the formulas and their boundary conventions.
* [paired_fig.py](paired_fig.py) and [rounded_fig.py](rounded_fig.py) print the TikZ source of the first figure in each paper. All figures are embedded. Compile with `latexmk -pdf Paired.tex` and `latexmk -pdf Rounded.tex` in a TeX distribution with the listed packages.

Both papers and the accompanying formal work were developed with AI assistance.
