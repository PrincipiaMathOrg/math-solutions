# Quadratic remainder sums at all orders

For a positive integer $N$, take all $N$ fractional parts $\{k^2/N\}$ with multiplicity. The two papers answer the follow-up questions in [MathDB 370786](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-370786/mathdb-370786-solution.tex) and [370787–370788](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-370788/mathdb-370788-solution.tex). The archive already proves the original conjectures. [PR 18](https://github.com/PrincipiaMathOrg/math-solutions/pull/18) supplies related formal proofs.

| Question | Where to look |
| --- | --- |
| What is the multiplicity of a given fraction, including at even moduli? | [Fibres, pp. 2–6](Fibres.pdf#page=2), 370786 Tasks 2–3 and 370788 Task 2 |
| How does multiplication by a unit affect the sums? | [Fibres, pp. 7–10](Fibres.pdf#page=7), exact equality classes and mean squares |
| How large can the first-order errors be? | [Fibres, pp. 11–20](Fibres.pdf#page=11), 370786 Task 4, 370788 Task 3 and [370789](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-370789/mathdb-370789-solution.tex) Task 2 |
| How much work is needed to evaluate the class-number inversion? | [Fibres, pp. 21–25](Fibres.pdf#page=21), 370788 Task 5 |
| What are the ordinary moments and which special values occur? | [Moments, pp. 2–6](Moments.pdf#page=2), 370786 Task 5 and 370788 Task 4 |
| What are the limiting laws and the sharp upper endpoint? | [Moments, pp. 7–15](Moments.pdf#page=7) |
| How do the count and prime divisors of near-extremizers depend on the sample size? | [Moments, pp. 16–42](Moments.pdf#page=16) |

For example, the sign-corrected Bernoulli sum $F_r$ normalized as on page 2 of *Moments* has sharp unattained upper endpoint $\zeta(r-1/2)$ for each integer $r\ge2$. Finite lists of distinct orders have a joint limiting density that is smooth in the open positive orthant, also along fixed arithmetic progressions.

The cutoff $N\le X$ changes the second term in the logarithm of the upper-tail probability. In the notation of Theorems 4–5 the change occurs at $\tau=\pi^2/(6a)$ with $a=r-1/2$. At the same threshold, the conditional proportion of included primes near the cutoff changes its limiting profile. Sections 7–8 treat several conditions together and smaller windows. The fourth coefficient at $a=1$ recovers a coefficient of [Weingartner](https://arxiv.org/abs/1011.4262v1) for the natural-density problem.

The first-order comparison in *Fibres* uses [Sil’s complete first-moment formula](https://math.stackexchange.com/a/5141323). It extends the results of [Paired](https://github.com/osvo/math-solutions/blob/dcc58d55f3cf238700bd496d03c13600c0abd67a/mathdb/357173/Paired.pdf#page=8) to all moduli through an explicit factor recording which discriminants occur. The extreme-count results include fixed progressions and their squarefree subfamilies when nonempty.

## What Lean checks

[SquareFibres.lean](SquareFibres.lean) proves the finite counts on [page 26 of Fibres](Fibres.pdf#page=26) with the indicated factorizations supplied as hypotheses. The namespace is `Principia.MathDB.SquareFibres`.

* `fibre_count` counts the solutions to $ck^2\equiv t^2gu\pmod{t^2gD}$ when $t,g,D>0$, $(g,D)=1$ and $c$ is a unit. It proves the factor $t$ by a bijection and separates the other two factors by the Chinese remainder theorem.
* `fibre_count_squarefree` shows that for $g=h^2s$ with $s$ squarefree the count is $th$ times the number of solutions of $cj^2\equiv gu\pmod D$. It does not require $(h,s)=1$. The special case `fibre_count_denominator_one` proves the multiplicity $th$ at zero.
* `no_fibre_odd_power_card` proves zero multiplicity for $q=p^{2i+1}v$ when $p$ is prime, $p\mid D$, $p\nmid vu$, and $c$ is a unit modulo $qD$.

The written reduction from valuations to those inputs, the character formulas and the analytic results belong to the papers. The Lean module is self-contained apart from Mathlib. No Comparator claim is made.

In a clean copy of this directory, use Lean 4.31.0 with [Mathlib fabf563](https://github.com/leanprover-community/mathlib4/tree/fabf563a7c95a166b8d7b6efca11c8b4dc9d911f) and its dependencies already on `LEAN_PATH`. In a POSIX shell run the following.

```sh
set -e
export LEAN_PATH=".:${LEAN_PATH}"
lean -DautoImplicit=false -o SquareFibres.olean SquareFibres.lean
leanchecker SquareFibres
lean -DautoImplicit=false AuditFibres.lean
```

[AuditFibres.lean](AuditFibres.lean) prints the axiom dependencies of all 14 public theorems. Each uses a subset of `propext`, `Classical.choice` and `Quot.sound`.

## Finite checks and reproducible figures

The scripts require Python 3.10+ and its standard library. Keep the files together and run the commands from their directory.

```sh
python check_moments.py
python check_moments.py --figure
python check_fibres.py
python check_transition.py
```

* [check_moments.py](check_moments.py) checks all 295,296 residue multiplicities through modulus 768 and the exact rational identities for orders 1–8. The figure option emits the TikZ code for the two curves on the first page.
* [check_fibres.py](check_fibres.py) compares all 11,230 unit multipliers through modulus 192 at orders 1–6. It also compares five methods of evaluating the class-number inversion on 609 discriminants through 3,000 and on the eight displayed examples. The program counts operations of specified kinds. It includes additional validation steps and runs the deterministic methods only.
* [check_transition.py](check_transition.py) checks finite prime-pattern inequalities with rational arithmetic. Its numerical integration is a floating-point diagnostic for the expansions, separate from the proofs of the limits.

For the papers use `latexmk -pdf Moments.tex` and `latexmk -pdf Fibres.tex`. Both [Moments.tex](Moments.tex) and [Fibres.tex](Fibres.tex) contain their figures. This work was developed with AI assistance.
