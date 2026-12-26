# MathDB 348574 · Variation of centered maximal averages

[Manuscript](Maximal.pdf) · [LaTeX source](Maximal.tex) · [Original solution and follow-up tasks](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-348574/mathdb-348574-solution.tex)

Principia's solution already disproved the proposed uniform variation inequality below exponent one. This note studies the replacement estimates and optimal constants. Throughout, S and T denote the p-th powers of the best variation ratios.

| Task | Result |
| --- | --- |
| 2 | On an interval of L sites, S is asymptotic to σ(p) L^(1−p). Section 6 gives the exact variational coefficient with attainment among pure jump inputs. The sharp order also holds for L arbitrarily positioned nonzero sites. |
| 3 | The limit of σ(p) as p approaches 1 from below equals the optimal total-variation constant. Whether that constant is 1 remains open here. |
| 4 | For a cap of R lattice steps, T is asymptotic to τ(p) R^(1−p). Equations (10) and (11) give finite enclosures converging to the optimum for each R. For a cap of one the value is exact in closed form. A block is suboptimal for all sufficiently large caps at each fixed exponent below one. |
| 5 | For 1/2 < p < 1 the output variation is bounded by a constant depending on p times V_p(f)^p ‖f‖_p^(1−p), with optimal powers. At p = 1/2 the output difference belongs to weak ℓ^(1/2). The numerical interpolation constant is not optimized. |

## Checks

With Python 3.10 or newer, standard library only, run without disabling assertions.

~~~sh
python witness.py
python check_profiles.py
~~~

- The first program certifies the 213-site witness for p = 3/4 and R = 60 in Section 11. All window averages are compared exactly. Rational bounds for fourth roots give a gap greater than 0.03029 between the output cost and the best single-block ratio multiplied by the input cost.
- The second program tests the block formulas at 10,500 parameter triples, checks the dyadic decomposition and 30,618 adjacent-window comparisons for all 2,187 seven-site profiles with values in {0,1,2}, and tests the signed slope formula at 3,375 triples. It also exhibits a failure of coordinate monotonicity at radius two.
- The limit theorems and the transfer of the endpoint constant use written proofs. The scripts are checks of finite identities and examples.

Compile the manuscript twice with pdfLaTeX in a standard TeX Live installation with newtx and Source Sans Pro.
