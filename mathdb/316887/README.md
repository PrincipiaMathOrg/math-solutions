# Limits and certified evaluation of Hermite means

Two notes address Tasks 2–5 after the [Principia proof of Conjecture 22](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-316887/mathdb-316887-solution.tex).
The [original paper of Horwitz](https://files.ele-math.com/articles/jmi-02-08.pdf#page=21)
asks which limits can occur for a fixed function. The translated reciprocal
examples already appear in the [solution for MathDB 316888](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-316888/mathdb-316888-solution.tex).

## Which fixed functions give a limit?

[Limits of Hermite means for a fixed function](Limits.pdf) · [TeX](Limits.tex) · [Exact checks](check_limits_exact.py)

Assume that every sufficiently high derivative of a smooth real function
is nowhere zero on the positive axis. The following tests are equivalent.

* The means converge on just **one interval** for one fixed positive
  difference of the two interpolation orders, as the smaller order runs
  through all sufficiently large integers.
* The ratios of successive absolute Taylor coefficients converge at one
  positive center.
* The means converge locally uniformly in both endpoints and uniformly
  over **all splits** of the orders.

The only full limits are translated harmonic means and their arithmetic
limit. For finite Taylor radius the distance of the nearest singularity
from zero gives the shift. The paper characterizes convergence using the
positive representing measure and computes the first correction at a pole
of any order. Entire examples have every value between the arithmetic
mean and one endpoint as a cluster value, under any choice of one split
at each degree.

## What changes when the exponent varies?

[Two-parameter limits and certified evaluation of Hermite means](Powers.pdf) · [TeX](Powers.tex) · [Evaluator](hermite_mean.py) · [Tests](check_hermite.py)

Write n for the degree bound and k for the difference of the orders.

* The first correction to the harmonic limit is uniform down to k = 1.
  An expansion to every fixed order also gives strict eventual ordering
  in k, except for the exact reciprocal case.
* The joint law for p/n and k/n includes the two infinite regimes,
  endpoint transitions and the cases 0, 1/2 and 1 for p/n. These give
  harmonic, geometric and arithmetic limits, independent of the split.
* The evaluator uses reciprocal moments and rounded binary powers with
  proved error bounds. For fixed positive endpoints and powers in a
  compact set, L bits of absolute accuracy take O(L(L + log n)) rational
  arithmetic operations, uniformly in the split. The paper gives a
  separate bit bound.

## Reproduction

Use Python 3.10 or later with assertions enabled. No external packages
are required.

    python check_limits_exact.py
    python check_hermite.py

The first script checks the polynomial identities of the marginal and
integration-by-parts calculations, as well as finite rational examples.
The second checks 300 binary powers, 144 direct moment expansions, 84
intervals against confluent divided differences and 18 known means.
It also tests orders of size 10^100 at opposite extremes of the split.

For an enclosure of the mean of log(t) on [1,2] use the integer extension
at p = 0.

    from hermite_mean import enclose
    print(enclose(1, 2, 10**100, 0, 0, '1e-10'))

Supply endpoints, p and tolerance as rational strings, integers or
fractions. Use integer orders with m1 > m2 >= 0. Compile each TeX file
twice with pdfLaTeX for cross-references.

These are AI-assisted mathematical proofs. The scripts check the stated
identities and examples. The general arguments are in the two papers.
No Lean or Comparator claim is made.
