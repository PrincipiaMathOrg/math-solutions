# Sharp logarithmic interpolation of the gamma function

[Read the proof](Interpolation.pdf) · [TeX source](Interpolation.tex) · [Exact checks](check_schmidlin.py)

This note addresses the [four follow-ups to MathDB 372857](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-372857/mathdb-372857-solution.tex).
The proof of [Schmidlin's original Conjecture 36](https://arxiv.org/pdf/2601.21906#page=26)
and the optimal additive constant 4 are already in the Principia solution.

* **Task 2.** The normalized deficit has a unique minimum at x = 0 and
  α between 0.576456409483596595 and 0.576456409483596596.
  Its value lies between 0.0010001676272585 and 0.0010001676272586.
  Every minimizing sequence converges to the same pair. The lower limit at
  infinity is 1/576.
* **Task 3.** The optimizer of the unnormalized difference is a different
  parameter. It decreases strictly to one half. Its scaled displacement
  increases strictly to 1/12. The paper gives a uniform fifth-order error
  bound and an expansion procedure for arbitrary fixed orders.
* **Task 4.** The extension has a single threshold in u = x + 1, bracketed
  by 0.43305100085 and 0.43305100087. Below it the inequality reverses
  on an interval between two uniquely specified roots.
* **Task 5.** Sections 1–2 give a direct integral proof of the strict
  inequality with sharp constant 4, using only analytic estimates.

From this directory run

    python check_schmidlin.py

The checker uses Python 3 and its standard library. It evaluates finitely
many scalar inequalities by outward-rounded integer arithmetic, with
explicit bounds for the transcendental remainders. The monotonicity
arguments in the written proof extend these checks across each interval.
Compile the source with pdfLaTeX twice to resolve cross-references.

This is an AI-assisted mathematical note. The exact checks complement the
written proof. There is no Lean formalization or Comparator claim here.
