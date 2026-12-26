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

## Checks

Run python verify_beatty.py from this directory with Python 3.11 or later. It uses only the standard library. Exact arithmetic checks 4,840 finite identities, 440 truncated jumps, 100 extremal partial sums and the rational certificate 50579/49000 > 1. The finite identities include 320 endpoint equalities sensitive to the rounding convention.

These are written proofs with bounded computational checks. This note does not change the Lean modules or claim a formalization. It was developed with AI assistance. To rebuild the PDF, run latexmk -pdf Beatty.tex from this directory with TeX Live.
