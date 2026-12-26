# MathDB 369171 — The critical power for Taylor sections of geometric sums

[Manuscript](Sections.pdf) · [LaTeX source](Sections.tex)

For each positive integer q, take the power a of the geometric sum of length q, normalized to be 1 at zero. Every Taylor section for every length is zero-free on the closed unit disk exactly when 0 < a ≤ a*, where a* is the positive root of a* · 2^a* = 1.

The original square-root case is due to [Principia Math](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-369171/mathdb-369171-solution.tex). [Cinna Davis](https://github.com/1337isnot1337/solved-conjectures/blob/15fe0aa48b6510e85a12a9996fab6dea26208d6a/docs/kovalev-fractional-taylor-sections/PROOF.md) covered exponents through one-half and gave the sharp norm formula. The accompanying [scope note](https://github.com/1337isnot1337/solved-conjectures/blob/15fe0aa48b6510e85a12a9996fab6dea26208d6a/docs/kovalev-fractional-taylor-sections/EXPONENT-SCOPE.md) identified the upper obstruction. Sections 2–4 prove sufficiency on the remaining interval, including its upper endpoint.

## Follow-up results

| Task from the original note | Result here |
| --- | --- |
| 2 | Section 9 gives the equality cases and the leading deficit from the limiting segment norm. |
| 3 | Section 5 gives explicit circle and annulus bounds, uniform in the length and degree. |
| 4 | Theorem 1 gives the exact exponent range. The original negative-mass test works uniformly only through one-half. |
| 5 | Theorems 3 and 4 locate the nearest zeros. The two-term expansion allows q to grow with n provided n/q tends to infinity. Separate limiting equations cover a bounded number of complete blocks. |

## Reproduction

Use pdfLaTeX twice to build the note. Both verification programs require only Python 3.10 or newer with the standard library and assertions enabled.

~~~sh
python constants.py
python verify_sections.py
~~~

The first script uses rational intervals to check the constants. The second checks 1,230 small sections by exact Schur steps, confirms a real sign obstruction at exponent 3/4 and reproduces the numerical table by Newton iteration. The final columns in the numerical output compare the scaled root error and the ratio of the norm deficit to its asymptotic main term. The Newton runs sample the roots predicted by the formulas and do not enumerate all polynomial roots.

The mathematical proofs are analytic. The examples do not serve as a substitute for the exclusion of closer zeros in Section 7. This is an AI-assisted manuscript without proof-assistant certification or journal peer review.
