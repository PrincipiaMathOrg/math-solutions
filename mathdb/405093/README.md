# Length counts on the second hypersimplex

[Paths.pdf](Paths.pdf) and [its LaTeX source](Paths.tex) address the four
follow-up questions in the [original Principia solution](../../site-backup/mathdb-405093/mathdb-405093-solution.tex).
The unrestricted log-concavity result of Task 1 is prior work.

| Task | Result | Proof |
|---|---|---|
| 2. No diagonal vertices | Strict log-concavity in all dimensions, with jumps across the diagonal allowed | Sections 11–12 and 16–23, with two integer certificates |
| 3. Coherent paths | Strict log-concavity in all dimensions from Poullot's three-class enumeration | Sections 1–4 and Lean for the total count |
| 4. Wider endpoint mixtures | Arithmetic classification for eventual real-rootedness and an explicit finite criterion for all dimensions | Sections 5–9 |
| 5. Length distribution | Exact unrestricted mode, two-term moments and central limit theorems | Sections 10–15 |

## Ultra-log-concavity for every nonnegative mixture

[Ultra.pdf](Ultra.pdf) and [its source](Ultra.tex) treat the stronger
question mentioned in Section 4 of Paths. For any nonzero nonnegative
linear combination of Poullot’s three classes, divide each length count
by the corresponding binomial coefficient **using the actual degree of
that combination**. These normalized counts are strictly log-concave
in the interior of their positive support for every dimension d ≥ 4.
This includes the total and all three individual classes. It answers
[Poullot’s Problem 6, Oberwolfach 2023](https://ems.press/content/serial-article-files/48169#page=60)
for the specified recurrence and initial vector.

This proof uses analysis and exact integer and rational certificates.
From mathdb/405093 run the following with Python 3.10 or later and assertions enabled.

    python ultra/edges.py
    python ultra/mixed.py
    python ultra/central.py
    python ultra/outer.py
    python ultra/ledger.py

Each of the first two programs also accepts three separate parts named
finite, even and odd. To reproduce the full check in parts, run all three.
The finite parts include both parities of the lower strip. The even and
odd parts cover the upper strip at each parity. Sections 2–3 justify
the degree bounds for all the Newton checks. The last three programs
certify the analytic estimates in Sections 4–12.

## Lean 4.31.0

From the repository's mathdb directory, with its existing Mathlib pin:

    lake build Principia.MathDB.Problem405093Coherent
    python 405093/check_coherent.py

The [standalone module](../Principia/MathDB/Problem405093Coherent.lean)
takes the enumeration from [Poullot, Proposition 5.4](https://arxiv.org/abs/2411.14102v3).
In the namespace Principia.MathDB.P405093.Coherent the index m is d−4.
The definitions row and total use the original three polynomial classes and
their sum. The statements poullot and poullot_strict cover ordinary
log-concavity and strictness at every central length from 3 to floor(3(d−1)/2).
The audit checks the original rows, the output, both inequalities and all
159 named declarations in a temporary source copy. Private lemmas are
included. Only propext, Classical.choice and Quot.sound are allowed.

The geometric enumeration, general mixtures, diagonal restriction, Laguerre
classification, probability results and the stronger ultra-log-concavity
question do not belong to these formal statements. This addition does not
register a Comparator contract or change the project configuration.

## Exact checks

From mathdb/405093 run Python 3.10 or later with assertions enabled. Only the
standard library is required. The default arguments are the certificate sizes.

    python schur.py
    python monomials.py
    python examples.py
    python arcs.py
    python strips.py
    python independent.py

The first two check the finite Schur certificate and the seven monomial
witnesses by different arithmetic. The third illustrates formulas in the
paper, including rational Sturm counts. The fourth verifies the numerical
bounds in Fourier inversion by rational arithmetic.

The proof for paths without diagonal vertices uses the full run of strips.py.
It checks 256,320 nonnegative Newton coefficients and strict positivity of
every constant term. The degree bounds in Sections 21–23 make these finite
checks valid on infinite half-lines. The separate Green function expansion in
independent.py reproduces all 1,648,652 row entries for 2 ≤ m ≤ 1283 and
checks the grid directly for dimensions 4 through 20.

For a PDF build use a current TeX Live installation and run:

    latexmk -pdf Paths.tex
    latexmk -pdf Ultra.tex

This contribution was developed with AI assistance. The references in the
paper distinguish the input statements and earlier solutions.
