# Overpartitions, colored cuts and Gaussian multinomials

The [paper](Partitions.pdf) and [source](Partitions.tex) address the follow-ups to [Principia's MathDB 345259 note](../../site-backup/mathdb-345259/mathdb-345259-solution.tex) on Keith's conjecture.

The four-color example is due to Principia. The three-color example is due to [Myeongjin Kang](https://mathdb.com/abs/2610.00772). Both are credited in the note. The following results establish minimality and extend the examples.

| Number of colors | Minimum weight | Minimum area | Unique minimizing box up to transposition |
| --- | --- | --- | --- |
| 3 | 325 | 625 | 25 by 25 |
| 4 or more | 120 | 225 | 15 by 15 |

Weight and area are minimized independently. The finite proof applies uniformly in the number of colors. Section 4 explains why all potentially bad lines reduce to a finite list of triples, even with no fixed dimension bound.

## Unimodality in the weight for every rectangle

[Over.pdf](Over.pdf) and [its source](Over.tex) prove
[Dousse and Kim’s Conjecture 7.2](https://arxiv.org/pdf/1701.07915#page=18).
Sum over the numbers of marked sizes, then let the weight run from zero
to the area of the rectangle. The coefficients increase to a maximum
and then decrease. When both sides have length at least two, the only
possible tie is a pair of consecutive maxima.

For a shorter side M ≥ 50, the proof bounds the Fourier integral for
central second differences. For 3 ≤ M ≤ 49, a product of difference
operators annihilates each sequence as the longer side varies by twos.
This gives a finite sign certificate with no upper bound on the long side.
The two smallest widths are explicit.

The corresponding question at fixed weight with a varying number of
marks is Conjecture 7.1(ii). The statements use different variables.

## Fixed weight and varying marks

[Directions.pdf](Directions.pdf) and [its source](Directions.tex) address
Dousse–Kim 7.1(ii) and the positive part of Keith’s line question.
Let R be the largest number of distinct sizes realizable at a given
weight in a given box. For all sufficiently large R, the factorial
multiple j! h_j of the count with j marks is strictly log-concave except
possibly at the penultimate index at staircase weight in a square.
That exception really occurs.

In particular the marked-size counts are unimodal for sufficiently
large R. The same holds for all cuts whose nonzero increments have the
same sign. Theorem 2 classifies the fixed mixed directions which have
counterexamples at arbitrarily large R. It determines the sharp depth
of the last adjacent valley in a square staircase. The proof gives no
numerical threshold for R. The full fixed-weight problem remains open here.

## Fixed marks and varying weight

[Mahonian.pdf](Mahonian.pdf) and [its source](Mahonian.tex) study the
Gaussian multinomials in the fixed-mark rows of Dousse and Kim’s identity.
Section 11 gives the translation between the two sets of parameters.

* Theorem 1 proves the uniform local estimate of
  [Canfield, Janson and Zeilberger, Conjecture 1.4](https://arxiv.org/pdf/0908.2089#page=4)
  with one more term. Theorem 2 gives sharp Fourier decay, including
  the cubic estimate in their Remark 4.3 from five minority letters on.
* Theorem 3 gives Hermite limits for tilted Jensen polynomials, strict
  iterated log-concavity and positivity of interior Toeplitz minors of
  any fixed order. The number of letters can vary. The theorem specifies
  the required growth of the distance from both ends and of the number
  of letters outside the most frequent class.
* For ordinary log-concavity five minority letters suffice away from
  a bounded end region, and four do not. For a binary rectangle with
  both sides sufficiently large, the sharp interior starts at 26 from
  either end. The size threshold on the sides is not explicit.

## Other results of the first note

- For each number of colors at least three, every square from its threshold side onward has a counterexample at the staircase weight.
- For a class of fixed mixed-sign directions the two neighbors can exceed the middle coefficient by factors of order the square root of the side length.
- Zero-sum directions always give log-concave cuts. Same-sign directions, including coordinate lines, give unimodal cuts throughout the certified region of weight at most 325 or area at most 625.
- When M ≤ N and min(w, MN − w) ≥ 3 M³, all cuts are log-concave. The proof in Sections 2 and 5 is analytic and independent of the finite search.

## Reproduction

Run from this directory with Python 3.11 or later. No external packages are needed.

    python verify_minima.py
    python check_partitions.py
    python over/center.py
    python dk/splines.py
    python dk/scalar.py
    python dk/mahonian.py

The first program checks 5,751,860 profiles after removing repeated states. The only 21 failures of the log-concavity test are square staircases of sides 5 through 25, each with a single defect at the penultimate degree. The program then excludes 40,379 unrestricted triples up to symmetry and 5,197 additional planar ones. It checks the upper-bound witnesses as well.

The second program computes all exceptional profiles from a separate generating product. It compares the product to direct partition enumeration on 36 small boxes, then checks the missing-pair formulas and explicit families through side 500. These small checks supplement the general proofs.

The third program verifies the 532,344 positive initial entries in
Section 6 of Over and cross-checks 7,752 values by the largest-part
recurrence. Run with assertions enabled.

The two uniform-density checks in Directions use 164,317 strictly
positive spline coefficients and rational bounds in the remaining
range. They do not check a guessed cutoff for R. The last program
reproduces the partition check in Mahonian and tests 2,693 small
multiplicity profiles against the moment formulas.

Rebuild the four notes with TeX Live.

    latexmk -pdf Partitions.tex
    latexmk -pdf Over.tex
    latexmk -pdf Directions.tex
    latexmk -pdf Mahonian.tex

These are AI-assisted written proofs with exact finite computations.
No Lean formalization is claimed.
