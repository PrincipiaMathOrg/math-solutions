# MathDB 325243

These four notes address the four follow-up tasks in [the existing solution](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-325243/mathdb-325243-solution.tex). They were developed with AI assistance. The proof of the finite counterexample at k = 155 is also formalized in Lean.

## Excess degree for powers of a quadratic

[Gap.pdf](Gap.pdf) · [TeX](Gap.tex) · [Lean 4.31.0](../Principia/MathDB/Problem325243Gap.lean)

For fixed 0 < θ < π/2, put α = π/θ. Let dₖ be the minimum degree of a nonzero
polynomial with nonnegative coefficients divisible by (1−2 cos(θ) z + z²)ᵏ.
After [Example 2.11](https://arxiv.org/pdf/1210.6868#page=6), Kepka and Korbelář conjecture dₖ ≤ ⌈kα⌉ + 1.

* For nonintegral α the excess dₖ − kα is bounded above and below by positive
  angle-dependent multiples of log k for all sufficiently large k. Both bounds
  hold also for strictly positive coefficients. Sections 1–7 give the analytic
  proof. For integral α the weak minimum is exactly kα.
* For P = 174 − 107z + 174z² and k = 155, the proposed bound is 388.
  The weak and strict minimum degrees are **both 389**. Section 8 and
  the Lean module prove this finite counterexample. The monic form occurs
  in the theorem additive_counterexample. No numerical root approximation
  enters the proof.
* Section 9 gives a second exact counterexample at a fifth root of unity,
  using a Cauchy matrix to find a separating polynomial. Sections 10–12
  determine the transition for squares, prove the proposed bound for cubes
  and give a family with excess one for each k ≥ 2.

From mathdb, with Mathlib available at the pinned version, run

    lake env lean Principia/MathDB/Problem325243Gap.lean
    python 325243/check_gap.py
    python 325243/verify_k232.py

The first Python check independently forms P¹⁵⁵ and verifies the two
integer lists, the sine recurrence, the exact polynomial, both public
conclusions and all 56 named declarations including private lemmas.
Use --integers-only to skip the Lean run. The second checker uses rational
enclosures for the 582 inequalities at k = 232. The searches used
floating-point linear programming. The verifiers only consume the final
integer data. The asymptotic theorem is a written proof. No Comparator
contract or project configuration is changed.

## Task 5 — Exact optimization at every degree and order

[Exact.pdf](Exact.pdf) · [TeX](Exact.tex)

For real rational functions P(z)/(1−az)ˢ of order p at the exponential, the numerator degree bound n and denominator degree s may differ. Sections 1–8 give a terminating algorithm for **every n ≥ 0, s ≥ 1 and p ≥ 2** in this single-pole class. The class is empty precisely when p > n+1. Otherwise its optimum is positive, attained and algebraic. For 2 ≤ p ≤ n it strictly exceeds the polynomial maximum.

The lower problems require nonnegative forward differences sufficiently far along a Taylor tail. For the upper certificate we test strict positivity **at a fixed candidate radius**. The proof treats the loss of degree, zeros escaping to infinity and a possible loss of rank when the pole varies.

Sections 9–11 prove that only finitely many optimal pole parameters occur. They give an algorithm to list them all and decide uniqueness of the maximizing function. The last possible pattern of moving integer zeros leads to a determinant involving consecutive Laguerre polynomials. Section 12 computes the dimension of the numerator set at each listed pole and decides whether it is a polytope.

Run from this directory with Python 3.10 or newer, with assertions enabled.

~~~text
python -B check_rectangular.py
python -B check_escape.py
python -B check_poles.py
~~~

These are exact arithmetic checks of representative identities and boundary cases. The proofs use real quantifier elimination. The general optimization loop is not implemented in the checkers. No practical complexity bound, result for several distinct poles or nonlinear method guarantee is claimed.

## Task 5 — The specific order-three optimum in degree five

[Radii.pdf](Radii.pdf) · [TeX](Radii.tex)

For order three and type (5,5) with a single repeated real pole, the unique maximizer has radius strictly between 9.16268878962 and 9.16268878963. Sections 2–5 specify the function and prove optimality. This improves the radius 9 construction in [Ait-Haddou](https://arxiv.org/abs/2611.06941). [Sunil](https://hexagonmath.org/pdf/2612.01797v1) gives asymptotic results and exact order-two optima. Their results are discussed in the note.

Sections 6–15 give earlier termination results for the balanced class. The new Exact paper resolves the remaining orders and treats unequal degree bounds. The following programs implement the degree-five certificate directly.

Run from this directory with Python 3.10 or newer, without the optimization flags that disable assertions.

~~~text
python -B verify_optimum.py
python -B crosscheck.py
python -B example.py
~~~

* `radius5.py` constructs rows in coefficient order from constant term upwards. Negative row label -1 denotes the leading-coefficient constraint at infinity. Sign reductions remove only positive factors. The actual linear elimination uses the unreduced minors.
* `verify_optimum.py` checks two exact polynomial remainders, isolates the pole and radius, proves the signs in the central box and nine outside intervals, and treats larger pole parameters by shortening the radius. Expect 51 positive Bernstein tables with 373 entries.
* `crosscheck.py` reconstructs the 14 rows and 11 triples, compares the removed factors, and recomputes the 51 tables by another coefficient transform. It shares the candidate constants and compares its formulas with the first implementation. The displayed decimal approximation takes no part in sign decisions.
* `example.py` is a separate, wholly rational witness of radius 73/8. It verifies the coefficients, infinite tail and order-three equations. It is not needed for optimality.

## Tasks 2–4 — Finite positivity and powers of a quadratic

[Multiples.pdf](Multiples.pdf) · [TeX](Multiples.tex)

The last index forcing constancy is one plus the minimum degree of a multiple with every coefficient positive. Sections 1–5 also give optimal norm-dependent error bounds, the rate of deterioration when coefficients vanish, and a support classification of extreme rays for every finite test length.

Sections 6–7 disprove the reciprocal truncation conjecture in [Kepka and Korbelář, Section 3](https://arxiv.org/abs/1210.6868) and compute the best cost within that method. Sections 8–12 determine the limiting degree per copy of a quadratic while retaining the prescribed factors exactly. The separate additive bound after Example 2.11 is disproved in Gap.

~~~text
python -B check_multiples.py
~~~

The checks cover the rational counterexample, 120 reciprocal witnesses, 2,048 sparse support tests, 35 simplex vertices and 30 tail cones with 73 rays. The limiting proofs rely on the analytic results cited in the manuscript.
