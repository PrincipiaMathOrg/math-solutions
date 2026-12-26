# Minimal obstructions in the colored partition array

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

## Other results

- For each number of colors at least three, every square from its threshold side onward has a counterexample at the staircase weight.
- For a class of fixed mixed-sign directions the two neighbors can exceed the middle coefficient by factors of order the square root of the side length.
- Zero-sum directions always give log-concave cuts. Same-sign directions, including coordinate lines, give unimodal cuts throughout the certified region of weight at most 325 or area at most 625.
- When M ≤ N and min(w, MN − w) ≥ 3 M³, all cuts are log-concave. The proof in Sections 2 and 5 is analytic and independent of the finite search.

The unrestricted two-color question remains open here.

## Reproduction

Run from this directory with Python 3.11 or later. No external packages are needed.

    python verify_minima.py
    python check_partitions.py
    python over/center.py

The first program checks 5,751,860 profiles after removing repeated states. The only 21 failures of the log-concavity test are square staircases of sides 5 through 25, each with a single defect at the penultimate degree. The program then excludes 40,379 unrestricted triples up to symmetry and 5,197 additional planar ones. It checks the upper-bound witnesses as well.

The second program computes all exceptional profiles from a separate generating product. It compares the product to direct partition enumeration on 36 small boxes, then checks the missing-pair formulas and explicit families through side 500. These small checks supplement the general proofs.

The third program verifies the 532,344 positive initial entries in
Section 6 of Over and cross-checks 7,752 values by the largest-part
recurrence. Run with assertions enabled.

Rebuild the two notes with TeX Live.

    latexmk -pdf Partitions.tex
    latexmk -pdf Over.tex

These are AI-assisted written proofs with exact finite computations.
No Lean formalization is claimed.
