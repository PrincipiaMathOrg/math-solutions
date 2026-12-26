# The sharp Beatty logarithm bound

The [note](Beatty.pdf) and its [source](Beatty.tex) answer the follow-up questions in the Principia write-ups for [MathDB 330197](../../site-backup/mathdb-330197/mathdb-330197-solution.tex) and [MathDB 330198](../../site-backup/mathdb-330198/mathdb-330198-solution.tex).

The sharp universal constant is 2 log 2, with natural logarithms. It is the same for complementary irrational pairs. Neither supremum is attained. Keeping the first summand separate makes a convex upper bound possible below 2. The two sides of the jump at 2 give sharpness, including for complementary arguments.

## Where to find each result

| Project | Follow-up | Pages |
| --- | --- | --- |
| 330197 and 330198 | Task 2, optimal bound | 1–2 |
| 330197 | Task 3, shifted denominator | 3 |
| 330197 | Task 4, parameter bounds | 2 |
| 330197 | Task 5, rational identity | 1, 3 |
| 330198 | Task 3, one-sided limits and jumps | 3 |
| 330198 | Task 4, modulus and exact pointwise exponent | 3–4 |
| 330198 | Task 5, complementary counterexample | 2 |

## Lean verification

The [new module](../Principia/MathDB/Problem330197Sharp.lean) imports [Problem330197](../Principia/MathDB/Problem330197.lean) unchanged. The main declarations in the namespace `Principia.MathDB.P330197` are

- `beatty_identity` and `polanco_conjecture1`, which discharge the existing series identity and first conjecture.
- `beatty_strict_bound`, `beatty_approach` and `beatty_optimal`, which give the strict inequality, approximation by complementary pairs, both suprema and nonattainment.
- `beatty_remainder`, which proves that truncating R after L positive terms leaves an error strictly between 0 and 1/L.
- `beatty_explicit_counterexample`, which proves E(a,b) > 50579/49000 for a = 2 − √2/100 and b = a/(a−1). This also supplies an explicit counterexample to the proposed bound by 1.

From the mathdb directory, using the project's Lean and Mathlib v4.31.0, run

    lake build Principia.MathDB.Problem330197Sharp
    python 330197-330198/check_beatty_axioms.py
    python 330197-330198/verify_beatty.py

The axiom audit checks all 63 named declarations in the new module, including private lemmas, against propext, Classical.choice and Quot.sound. It also checks seven independently stated type assignments. These are local checks. No Comparator verdict is claimed.

The shifted identity, rational extension, general jump formula, additional parameter estimates and pointwise regularity results remain written proofs. The standard-library Python verifier checks 4,840 finite identities, 440 truncated jumps, 100 extremal partial sums and the rational certificate 50579/49000 > 1. The finite identities include 320 endpoint equalities sensitive to the rounding convention.

The work was developed with AI assistance. To rebuild the PDF, run latexmk -pdf Beatty.tex in this directory with TeX Live.
