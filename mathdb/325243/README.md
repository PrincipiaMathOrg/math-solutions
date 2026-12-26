# MathDB 325243

These two notes address the four follow-up tasks in [the existing solution](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-325243/mathdb-325243-solution.tex). Both are AI-assisted written proofs. The code checks finite assertions using only integers and rational numbers. No Lean formalization is claimed here.

## Task 5 — Exact certificates for repeated-pole radii

[Radii.pdf](Radii.pdf) · [TeX](Radii.tex)

For order three and type (5,5) with a single repeated real pole, the unique maximizer has radius strictly between 9.16268878962 and 9.16268878963. Sections 2–5 specify the function and prove optimality. This improves the radius 9 construction in [Ait-Haddou](https://arxiv.org/abs/2611.06941). [Sunil](https://hexagonmath.org/pdf/2612.01797v1) gives asymptotic results and exact order-two optima. Their results are discussed in the note.

Sections 6–15 give a general decision procedure for a prescribed positive algebraic radius. Exact optimization terminates for every order p ≤ 5 and every p ≥ s−2, in particular for all orders when s ≤ 8. Sections 13–15 use a unit-interval test, the moment geometry at polynomial maximizers and a second bound on the effective pole multiplicity. Finite termination for 6 ≤ p ≤ s−3 is left open. This is a termination theorem using real quantifier elimination. The programs below implement the much smaller direct certificate for degree five.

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

Sections 6–7 disprove the reciprocal truncation conjecture in [Kepka and Korbelář, Section 3](https://arxiv.org/abs/1210.6868) and compute the best cost within that method. Sections 8–12 determine the limiting degree per copy of a quadratic while retaining the prescribed factors exactly. The distinct additive bound after Example 2.11 in the cited paper is left open.

~~~text
python -B check_multiples.py
~~~

The checks cover the rational counterexample, 120 reciprocal witnesses, 2,048 sparse support tests, 35 simplex vertices and 30 tail cones with 73 rays. The limiting proofs rely on the analytic results cited in the manuscript.
