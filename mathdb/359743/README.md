# Sharp stability and the zeros of the type-A minuscule Turán polynomial

This directory addresses the [follow-up questions in MathDB 359743](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-359743/mathdb-359743-solution.tex). It also identifies the zeros in that problem with the critical points of two maps describing a matrix eigenvalue problem. Each paper is self-contained.

## Results by question

Use the notation of the linked solution, $D_m=N_m^2-N_{m-1}N_{m+1}$.

* **Task 1, prior work.** The linked solution already proves the original stability assertion and gives the Chebyshev factorization. See also [Ding, Newton and Zeng, Corollary 1.6 and Theorem 1.7](https://arxiv.org/abs/2612.09362v1) for stability and simplicity results.
* **Task 2.** [Zeros, Theorem 1](Zeros.pdf) shows that just one conjugate pair maximizes the real part among the nonzero roots for every $m\ge 3$. The maximum is $-C/m^2+O(m^{-4})$, with $3.169617255103<C<3.169617255104$. The constant comes from the first nonreal root of $\sin t=-t$ in the first quadrant.
* **Task 3.** [Zeros, Theorems 2–4](Zeros.pdf) gives the limiting law of the nonzero roots without rescaling. It is the law of $-\tan^2(A/2)$ for $A$ uniform on $(0,\pi)$. The paper also gives a transition at absolute moment order $1/2$ and three terms for each chordal Wasserstein distance of fixed order $1\le p\le\infty$. [TeX source](Zeros.tex)
* **Task 4.** [Balanced, Theorem 1](Balanced.pdf) gives the exact real parameter set $c\le 1$ or $c\ge 8/5$. More generally, for $r\ge1$, $d\ge0$, the corresponding upper ray for $N_mN_{m+d}-cN_{m-r}N_{m+d+r}$ over all $m\ge r+1$ starts at

$$
 \prod_{j=1}^3 \frac{(r+j)(r+d+j)}{j(2r+d+j)}.
$$

* **Task 5, prior work.** Every spacing works at $c=1$ by [Ding, Newton and Zeng, Corollary 1.6](https://arxiv.org/abs/2612.09362v1). The parameter theorem incorporates this case. [Balanced](Balanced.pdf) also treats nonnegative mixtures of products with a common sum of indices. After the forced zeros at zero are removed, strict stability holds universally for two or three factors and can fail for four or more. [TeX source](Balanced.tex)

## Why a paper on matrix eigenvalues?

[Contours, Section 10](Contours.pdf) identifies the roots of $D_n/x^2$, after the substitution $w=(1+x)/(1-x)$, with the complete critical sets of the two rational maps for the reversal subspaces of $K_n(\rho)=(\rho^{|j-k|})$. Each root determines a cusp at the level $N=n$.

For $n\ge3$ and $N>0$ the locus where an eigenvalue of a given type has modulus $N$ is a Jordan curve exactly when $N\ge n$ or when $n=3$, the type is 1 and $N>1$. This proves [Fikioris and Mavrogordatos, Conjecture 4.5](https://arxiv.org/abs/1812.06437v3) and corrects [Fikioris and Papapanos, Conjecture 5.5](https://arxiv.org/abs/2104.11527v2). The exception has equation $|\rho^2-1|=N$. The paper gives an argument-principle proof of the latter authors’ counting rule, treats lower levels, and computes the local law for the area of each emerging loop. [TeX source](Contours.tex)

## Reproduction

Compile each TeX file with latexmk -pdf from this directory using a recent TeX Live installation. The figures are embedded. The following programs use only the Python 3.10+ standard library.

~~~text
python check_minuscule_zeros.py
python check_balanced.py
python check_phases.py
python check_contours.py --max-n 12
python illustrate_zeros.py
python check_loops.py
~~~

The first program certifies the interval for $C$ with rational bounds and checks the polynomial identity through $m=18$. The next two verify translated polynomial coefficients, rational comparisons, phase identities and the four-factor counterexample. The fourth checks the rational maps and the characteristic polynomial on exact interpolation grids, including singular parameters, for $3\le n\le12$.

The last two programs use floating point. They illustrate the cost of an explicit coupling and the loop area constant $27/5$ in dimension three. These computations do not certify limiting statements or solve a transport optimization problem.

These AI-assisted written proofs include finite checks. The general theorems rely on the arguments in the papers. No Lean, Comparator or peer-review claim is made.
