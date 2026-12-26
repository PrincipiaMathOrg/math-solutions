# MathDB 348827 · Distinct polynomial parts and sharp boundaries for odd subset sums

[Manuscript](OddParts.pdf) · [LaTeX source](OddParts.tex) · [Original question and follow-ups](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-348827/mathdb-348827-solution.tex)

Let a_j(n) count subsets of the first j positive odd integers with sum n, and put f_j(k) = a_j(kj) for 1 ≤ k < j. The [original problem](https://arxiv.org/abs/2011.14502) on modes was already answered by Principia using Pak–Panova. The results here address the follow-ups.

| Task | Conclusion |
| --- | --- |
| 2 | Section 12 constructs a chain matching and an explicit rank map on the remaining endpoints. The missing targets form a terminal list. The residual inequality uses Section 10. A purely combinatorial proof of that inequality is still open here. |
| 3 | Only j = 6 fails log-concavity. The only equality at an interior index is (10, 5). The full unsampled product is strictly log-concave at distance at least 279 from the edges for every j ≥ 39. Both cutoffs are sharp. The optimal boundary uniform over all j is 391. |
| 4 | Every fixed positive arithmetic progression yields eventual strict log-concavity after removing zeros forced by the gcd. Sections 1–5 give a uniform theorem for positive integer-valued polynomial weights, including positivity of fixed-order Toeplitz minors, simple negative Jensen zeros and iterated log-concavity for arbitrary integer steps in the interior. The general boundary is existential. |
| 5 | The smallest positive difference before the center is sc(2j) − sc(j) for j ≥ 4 except j = 8, where it is 1. Here sc counts partitions into distinct odd parts. The note determines all ties, gives a uniform gap bound and computes two correction terms at the center. |

Odlyzko and Richmond already proved almost-unimodality for a wide family of polynomial weights. The references in the manuscript distinguish those results from the higher positivity statements and the effective odd-part boundaries.

## Reproduction

Use a standard pdfLaTeX installation with newtx and Source Sans Pro for the manuscript. Run pdfLaTeX twice. The mathematical checks below use Python 3.10 or newer with assertions enabled and a GCC or Clang target with 32-bit int, 64-bit unsigned long long and unsigned __int128.

~~~sh
python constants.py
python check_rows.py
python injection.py
cc -std=c11 -O3 -Wall -Wextra verify_boundary.c -o verify_boundary
./verify_boundary
~~~

On Windows use the corresponding executable ending in .exe. The final program has no input or network dependencies and expects

~~~text
boundary=279 cutoff=200000 rows=39..12000
finite=2312437476 uniform=199722
~~~

The C program proves strict inequalities using exact coefficient addition and one-sided integer rounding. Its last 199,722 comparisons cover all longer products at once. Section 9 proves the induction for that step. The Python programs check the rational bounds, 9,818,856 full-coefficient comparisons in rows through 390, all small-row witnesses, and 12,153 injection images through row 18. The last of these is an implementation test. The analysis and chain arguments provide the proofs for arbitrary rows.

This is an AI-assisted research note. The contribution has no Lean certification or journal peer review. The existing solution and formalization are unchanged.
