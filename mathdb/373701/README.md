# Densities for the continued-fraction persistence criterion

The [note](Persistence.pdf) and [LaTeX source](Persistence.tex) answer Tasks 2–5 in [Principia's MathDB 373701 write-up](../../site-backup/mathdb-373701/mathdb-373701-solution.tex). That write-up already rules out a natural density at fixed depth. We use the persistence criterion from [Hyman, Corollary 3.16](https://arxiv.org/abs/2603.18243v1), including convergent index zero.

## Results

| Follow-up | Result | Pages |
| --- | --- | --- |
| 2 | Full profile of subsequential limits and certified extrema for N = 10,000 | 3, 7 |
| 3 | Logarithmic density equals the exact sum of cylinder lengths | 2 |
| 4 | Uniform limiting law and a three-term expansion with a periodic third coefficient | 4–5 |
| 5 | Proportion asymptotic to 12/(π² log N) when N grows and N ≤ B^(6/11 − ε) for fixed ε > 0 | 5–6 |

At N = 10,000, integer arithmetic gives the following strict enclosures.

| Density | Lower endpoint | Upper endpoint |
| --- | --- | --- |
| Lower natural | 0.125367174324881 | 0.125367174324882 |
| Logarithmic | 0.125389043915743 | 0.125389043915744 |
| Upper natural | 0.125410904352400 | 0.125410904352401 |

Page 8 gives a separate audit of the finite survey. All 996 certified products agree with the archived Qstar values. The written threshold selects 126 bases while the archived final labels select 84. The discrepancy in the binary persistence indicator is 42 rows. Comparing all three labels gives 795 differences. This concerns the continued-fraction classifier only. It does not assess experimental measurements of digit dependence.

## Reproduction

From this directory, use Python 3.11 or later and a GCC or Clang target with 32-bit int, 64-bit unsigned long long and unsigned __int128. The programs use no external Python packages or floating-point arithmetic.

    cc -std=c11 -O3 -Wall -Wextra persistence.c -o persistence
    python check_persistence.py ./persistence
    python check_cylinders.py
    python check_survey.py

On Windows, pass the compiled path ending in .exe. The C program makes two ordered passes over 30,397,487 Farey fractions. Section 5 proves the absolute error allowances and explains the comparisons. The small-depth test independently checks 68,964 cell samples across depths 3 to 60. It includes the case where log N is below 2.

The survey script proves each required digit by an interval of rationals. It can write the products, maximizing indices and labels for both depths with the optional argument below.

    python check_survey.py --csv survey_exact.csv

To reproduce the comparison table, supply a local copy of [the author's survey_calibrated.json at revision 0ffdd7c](https://raw.githubusercontent.com/machyman/hyman2026eight/0ffdd7cf0e6f660c789b5fe95bdcef61fa1d48ca/data/survey_calibrated.json). The file has SHA-256 61633c18f730a07f3aa27703a06198aeba5e3a1a4c2ff008ce7af24e8e5dcf04. The script checks each Qstar and the full cross-tabulation.

    python check_survey.py --compare survey_calibrated.json

To rebuild the PDF with TeX Live, run latexmk -pdf Persistence.tex. This is an AI-assisted written proof with reproducible arithmetic checks. No Lean formalization is claimed.
