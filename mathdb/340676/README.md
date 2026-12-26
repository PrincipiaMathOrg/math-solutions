# MathDB 340676 — Interlacing and a tree code for the blade array

[Read the note](Blades.pdf) or compile the [standalone source](Blades.tex) with pdfLaTeX and run it twice for equation references.

The [original Principia proof](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-340676/mathdb-340676-solution.tex) already establishes gamma positivity. This follow-up treats its four further questions.

| Question | Result | Location |
| --- | --- | --- |
| 2 | A bijection from canonical indices to decorated plane increasing trees explains the factor four per branch. | Section 5 |
| 3 | Simple negative roots and strict interlacing for the gamma polynomials and the numerators. The gamma result allows any positive leaf weight. | Sections 2–3 |
| 4 | Exact variance, normal convergence, and a uniform local estimate with its first correction. | Section 6 |
| 5 | A weight on the original indices recovers the full branching-degree differential equation. | Section 5.2 |

Section 4 also identifies the limiting distribution of the roots by an explicit tail and density. Lemmas 1 and 2 separate the general beta-density argument from its specialization to the array.

## Optional reproducibility checks

Use ordinary Python 3.10 or newer with the standard library and assertions enabled. Run in this directory.

~~~sh
python blade_bijection.py 8
python moments.py
python verify_blades.py
python roots.py 50
python interlace.py 50
~~~

* The first program constructs all 105,219 canonical indices of sizes 1 through 8. It tests the inverse, gap counts, bits and weights, and compares refined totals to an independent insertion count of plane trees.
* The moment check carries out the two differentiations with exact Laurent polynomials. It compares both moments to the distributions through index 12.
* The next check compares the two polynomial constructions through index 35. It verifies 20 beta parameter and level combinations through degree 12, tests interlacing at five leaf weights through index 20 and reproduces the table of root counts. Only the printed limiting proportions use floating point.
* The last two checks use Sturm chains and rational isolating intervals for the unweighted gamma polynomials. The final check can take longer than the others. In the printed alternation strings, q marks the higher-index polynomial at a root of the reflected pair, in increasing order of the positive variable.
* The scripts share the integer polynomial recurrence in [compute.py](compute.py). None of the proofs relies on a finite test.

This is an AI-assisted mathematical manuscript. It has not undergone journal peer review or proof-assistant verification.
