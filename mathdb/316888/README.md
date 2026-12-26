# When do two Hermite means agree?

[Paper](Rigidity.pdf) · [TeX source](Rigidity.tex) · [Exact algebra checks](check_rigidity.py)

These results address [Tasks 2–5 of MathDB 316888](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-316888/mathdb-316888-solution.tex).
The counterexample to Horwitz's Conjecture 23 and the all-orders
classification on the positive axis are already in the Principia solution.

For two distinct order pairs, compare the means of the **same function**
on every subinterval. Assume the nonvanishing derivative condition of
Horwitz for each tested pair.

* **Different total degrees.** Equality forces a reciprocal with its pole
  outside the interval plus a polynomial of degree at most the smaller
  total degree. The two tested degrees may be arbitrarily far apart.
* **Equal total degree n.** The full exceptional family is given by
  the (n+1)st derivative equal to ±(Q raised to the power −(n+2)/2),
  with the sign outside and Q positive of degree at most two. Every
  order split at that degree then gives the same mean.
* **Skipping early degrees.** Independence starting at total degree n₀
  gives exactly the reciprocal family with polynomial freedom through
  degree n₀. The pole may be at an omitted interval endpoint.
* **Stability.** On a compact interval and with the regularity and scale
  controls in Theorem 3, a discrepancy at most δ between two consecutive
  degrees gives an explicit distance bound of order √δ. A smooth
  localized perturbation shows that the exponent is sharp in the
  specified derivative norm.

From this directory run

    python check_rigidity.py

The checker uses standard-library rational polynomial arithmetic.
It proves the displayed moment identities and the two adjacent differences
symbolically, checks the power series separately at 34 pairs, and tests
the recurrence calculations for gaps one through seven. The argument for
all degrees, including the resultant and the equations at infinity, is
in the written proof. An example of two different degrees
with matching fourth-order coefficient has (d,k) = (7,2), (17,8).

Compile the TeX file twice with pdfLaTeX to resolve the cross-references.
This is an AI-assisted mathematical note. No Lean or Comparator claim is made.
