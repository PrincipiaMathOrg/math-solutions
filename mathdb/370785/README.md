# MathDB 370785 · The sharp error in a quadratic remainder formula

[Research note](Quarters.pdf) · [TeX source](Quarters.tex) · [MathDB statement](https://mathdb.com/p/v901ec716b63/conjecture-on-the-floor-function-sum-for-a-product-of-powers) · [Chamberland and Dilcher, v1](https://arxiv.org/abs/2510.04387v1)

For distinct primes $p\equiv1$ and $q\equiv3\pmod4$, let $N=p^\alpha q^\beta$ with both exponents positive. Denote the right side of (7.1) as printed by $P_N$ and the actual normalized sum of square residues by $S_N$. With $U_p(t)=1+p+\dots+p^{t-1}$, the error is

$$P_N-S_N=2\,U_p(\lceil\alpha/2\rceil)\,U_q(\lceil\beta/2\rceil)\,h(-pq)\ \geq\ 4.$$

At $N=15$ the printed value is $26/3$ and the true value is $14/3$. The inner minus before the mixed class number must be a plus. The [companion note in PR 17](https://github.com/osvo/math-solutions/blob/dcc58d55f3cf238700bd496d03c13600c0abd67a/mathdb/357173/Paired.pdf#page=19) already gives the corrected formula. Here we prove the sharp lower bound, determine the equality cases, and supply the formal proofs.

* [CD.lean](CD.lean) proves the corrected identity for all exponents. The Lean variables `a,b` in `corrected71_full` represent $\alpha-1,\beta-1$. The variables in the printed formula use the same convention.
* [SignGap.lean](SignGap.lean) gives the exact gap, proves $h(-pq)\ge2$ by an explicit nonprincipal form and shows that equality in the gap requires and suffices for both exponents to be at most two and $h(-pq)=2$.
* [EqualityCases.lean](EqualityCases.lean) proves that the listed set has **44 distinct elements** and every member attains the minimum. Only the reverse inclusion in `reachesFour_iff_of_classification` takes the class-number-two list as an explicit hypothesis. The written proof uses [Baker](https://doi.org/10.2307/1970739) and [Stark, Theorem 1](https://doi.org/10.2307/2005481) to exclude additional pairs. This analytic classification is external to Lean.

## Four related statements in the Principia archive

The [7.2](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-370786/mathdb-370786-solution.tex), [7.3–7.4](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-370788/mathdb-370788-solution.tex) and [7.5](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-370789/mathdb-370789-solution.tex) notes already give written solutions, including the index correction in (7.14). The following files connect the proofs with the archived Lean declarations without editing those files.

| Problem | What the new proof supplies |
| --- | --- |
| 370786 · 7.2 | [BridgeClasses.lean](BridgeClasses.lean) proves the identity in $\mathbb Q$ with the archived geometric sum. In `P370786.Conjecture72` the sum and both character values are fixed before the prime pair is quantified. Even at exponents $(1,1)$, the four pairs in $\{3,7\}\times\{11,19\}$ force $0=16$ by alternating subtraction. The theorem `archived72_fixed_parameters_impossible` proves this obstruction for the Lean predicate. The written formula already has the prime dependence used in `archived72`. |
| 370787 and 370788 · 7.3–7.4 | `archived73` proves the floor identity for the rational class count, including the weight at 3. `archived74` applies `P370788.main_spine` to it. |
| 370789 · 7.5 | [ResidueMean.lean](ResidueMean.lean) and [FloorLimits.lean](FloorLimits.lean) prove the mean limit by finite differencing and deduce all four limits. [BridgeLimits.lean](BridgeLimits.lean) supplies the missing limit in `P370789.printed_limit`. The literal last quotient tends to $-1/8$. Changing the numerator to $f(4m+3)$ gives $-1/4$. |

For Garcia’s paired sum, `garcia_limit` gives the ratio limit and `pairedGap_progression` gives the four slopes. [FormGrowth.lean](FormGrowth.lean) constructs arbitrarily large class sums on a prime subsequence in each row. [SharpPaired.lean](SharpPaired.lean) shows that the coefficients in $|A-D/3|\le cn+C$ are exactly $c>r/6$ in row $n\equiv r\pmod4$, and $c>1/2$ over all rows. Both assertions hold with or without restricting $4n-1$ to primes.

## Reproducing the Lean checks

Use separate clean directories with the matching Lean and Mathlib on the path. Work in a copy of this folder for each run. Include Mathlib’s dependencies on `LEAN_PATH`. The example commands use a POSIX shell and stop on the first failure. The commands below do not download dependencies.

Obtain the following pinned inputs, preserving their original bytes. The first two groups are needed for both runs.

1. Place [Problem357173Pair.lean](https://github.com/osvo/math-solutions/blob/dcc58d55f3cf238700bd496d03c13600c0abd67a/mathdb/357173/Problem357173Pair.lean) and [Problem357173Reduction.lean](https://github.com/osvo/math-solutions/blob/dcc58d55f3cf238700bd496d03c13600c0abd67a/mathdb/357173/Problem357173Reduction.lean) in the working directory.
2. Place the two files [Problem370788.lean](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/mathdb/Principia/MathDB/Problem370788.lean) and [Problem370789.lean](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/mathdb/Principia/MathDB/Problem370789.lean) under `Principia/MathDB/` in that directory.
3. For the full run, put [Problem370786.lean](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/mathdb/Principia/MathDB/Problem370786.lean) in the same subdirectory. Put [GarciaClass.lean](https://github.com/osvo/math-solutions/blob/dcc58d55f3cf238700bd496d03c13600c0abd67a/mathdb/357173/GarciaClass.lean) and [Sil’s Proof.lean](https://github.com/TheSil/mse_4654032/blob/53060445304b883229d9d3bf3dd05d8b14dfd972/Proof.lean) in the working directory. Sil’s project pins 4.34.0. The full check rebuilds this unmodified source under 4.34.1 using its `SquareResidue.closed_formula` and `orderClassNumberFormula`. See [Sil’s explanation](https://math.stackexchange.com/a/5141323).

### Finite means and all four limits

Use Lean 4.31.0 and [Mathlib fabf563](https://github.com/leanprover-community/mathlib4/tree/fabf563a7c95a166b8d7b6efca11c8b4dc9d911f). This run covers seven modules including the two archived ones. Its two audits check 20 declarations.

```sh
set -e
export LEAN_PATH=".:${LEAN_PATH}"
for m in Principia/MathDB/Problem370788 Principia/MathDB/Problem370789 \
         Problem357173Pair Problem357173Reduction ResidueMean FloorLimits BridgeLimits
do
  lean -DautoImplicit=false -o "$m.olean" "$m.lean"
  leanchecker "$(printf '%s' "$m" | tr / .)"
done
lean -DautoImplicit=false AuditLimits.lean
lean -DautoImplicit=false AuditBridgeLimits.lean
```

### Full proof with class numbers

Use Lean 4.34.1 and [Mathlib d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). This run covers 16 modules including the archived files and dependencies. The seven audits check 62 declarations, including all 20 in the first run.

```sh
set -e
export LEAN_PATH=".:${LEAN_PATH}"
for m in Principia/MathDB/Problem370788 Principia/MathDB/Problem370789 \
         Principia/MathDB/Problem370786 Proof Problem357173Pair Problem357173Reduction \
         GarciaClass ResidueMean FloorLimits BridgeLimits CD SignGap EqualityCases \
         BridgeClasses FormGrowth SharpPaired
do
  lean -DautoImplicit=false -o "$m.olean" "$m.lean"
  leanchecker "$(printf '%s' "$m" | tr / .)"
done
for a in AuditLimits AuditBridgeLimits AuditCD AuditGap AuditEqualityCases AuditBridgeClasses AuditSharp
do
  lean -DautoImplicit=false "$a.lean"
done
```

The audited declarations use at most `propext`, `Classical.choice` and `Quot.sound`. This check records axiom dependencies. A hypothesis in a theorem statement, such as the classification input above, remains a hypothesis. Lean 4.34.1 emits one deprecation warning in the unchanged `Problem370788.lean` for `Set.mem_setOf_eq`. No Comparator result is claimed.

## Finite verification and paper

With Python 3.10+ and the standard library, run `python check_quarters.py`. The [checker](check_quarters.py) sums the square residues directly and counts primitive reduced forms independently. The defaults test every modulus up to 6,000, the translated second moment through 600, and all 44 equality moduli, including those above 6,000. The stronger product formula on page 11 is a written proof with a finite check. The formal limit proof uses the preceding cubic inequality.

[quarter_fig.py](quarter_fig.py) reproduces the embedded TikZ figure. Compile `Quarters.tex` with `latexmk -pdf Quarters.tex`. This note and the formal work were developed with AI assistance.
