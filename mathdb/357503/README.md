# MathDB 357503 · How many roots do the entropy polynomials have?

The [September solution](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-357503/mathdb-357503-solution.tex) gives a counterexample at $k=50$. The three notes here address its four follow-up questions. They use the polynomials of [Yuster, Conjecture 3.9](https://arxiv.org/pdf/2302.12276v1#page=9) and [Wakhare, Conjecture 2](https://arxiv.org/pdf/2312.14743v2#page=2). Write $N_{k,r}$ for the count of roots in $(0,1)$, with $k>r\ge1$ integers. The leading equivalents hold both for distinct roots and with multiplicity.

**Prior work matters.** [Kang](https://doi.org/10.5281/zenodo.23718195) found at least four roots at $(48,1)$. The [December preprint](https://doi.org/10.5281/zenodo.24735481) proves minimality for $r=1$, gives the exact counts through $k=24$ for all $r$, and proves unboundedness in two regimes. Tasks 2 and 3 thus have prior answers. The results below also address all three questions in Section 7 of that preprint. The related entropy inequality was proved separately by [Ho](https://arxiv.org/abs/2601.19327).

## Direct answers

| Task | Result | Where to start |
| --- | --- | --- |
| 2. First integral failure | $k=48$, with four simple roots. Exactly two simple roots for $2\le k<48$. The finite proof here uses integer coefficients and at most one rational split per pair. | [EntropyRoots, Sections 6–7](EntropyRoots.pdf#page=7) |
| 3. Growth for integers | $N_{k,1}\sim\sqrt{k/(2\log\log k)}$. More generally replace the inner $k$ of the double logarithm by $k/r$ whenever $k/r\to\infty$. | [RootWaves, Theorem 1](RootWaves.pdf#page=1) |
| 4. Successive pairs | For $r=1$ the roots occur in gaps in $t=x/(1-x)$. The formulas locate the first root, roots on either side of each earlier peak, and pairs in the transition region. An implicit rounding rule leaves at most one uncertain gap for large $k$. | [RootWaves, Theorems 3–4](RootWaves.pdf#page=7) and [Corollary 6](RootWaves.pdf#page=11) |
| 5. Complete classification | **Exactly 119 coprime pairs**, or 167 without coprimality, have two roots. For every $k$ this is an initial interval in $r$, empty from $k=48$ on. Every other pair has at least four distinct roots. The lexicographically first pair with six roots is **$(31,30)$**. | [EntropyRoots, Theorem 1 and both tables](EntropyRoots.pdf#page=1) |

The full census through $k=47$ has 167 pairs with two roots, 712 with four and 202 with six, all simple. Beyond it the classification uses three interior signs, with an analytic proof for $k\ge512$. It does not give the exact count for every larger pair. The eventual statements for successive gaps do not rule out a double root in the last uncertain gap.

## Other exponents and the maximum

[RootScales, Theorem 5](RootScales.pdf#page=7) gives the leading constants when $p=r/k$ tends to a limit in $(0,1)$. They come from a heat equation for two periodized Gaussians. At fixed rational ratios there is a finite average over phases. The rate at which a sequence approaches the same rational ratio can change the answer. For instance, through odd primes $k$, the choices $(k-1)/2$ and $(k-1)/2-\lfloor k^{3/4}\rfloor$ for $r$ give limiting values of $N_{k,r}/\sqrt{k}$ in disjoint intervals $(0.68986669,0.68986670)$ and $(0.689762,0.689764)$.

If $p\to1$, put $B=\min(\log(k/(k-r)),(\log k)/2)$. Then $N_{k,r}\sim\sqrt{2kB}/\pi$. [Theorem 6 and Corollary 7](RootScales.pdf#page=12) give the second-order transition. For the maximum $M_k$ over $r$, also with coprimality imposed,

$$
\frac{\pi^2 M_k^2}{k}=\log k+\log\log k+2\log\frac{2}{1-\log 2}+o(1).
$$

The denominators within $o(\sqrt{k/\log k})$ roots of the maximum are exactly the sequences with $k-r=o(\sqrt{k/\log k})$. This leaves open the exact maximizer at finite $k$.

## Exact finite checks

```sh
python entropy_small.py --pair 31 30
python entropy_small.py --jobs 4 --list
python entropy_large.py
python entropy_heat.py
```

* [entropy_small.py](entropy_small.py) verifies the seven rational samples at $(31,30)$, both census tables, the 1,082 lower and upper bounds including $(48,1)$, and the 63 single cuts. The full run benefits from the optional `gmpy2` library. Plain Python integers also work.
* [entropy_large.py](entropy_large.py) verifies 387,672 strict signs for the 129,224 pairs with $48\le k\le511$, and the finite inequalities in the proof for the infinite range.
* [entropy_heat.py](entropy_heat.py) encloses the constants of [RootScales, Section 7](RootScales.pdf#page=8) by rational arithmetic with explicit tails. It uses the bounds on the whole phase circle proved in the note.

Each PDF has a standalone LaTeX source. Compile [EntropyRoots.tex](EntropyRoots.tex), [RootWaves.tex](RootWaves.tex) and [RootScales.tex](RootScales.tex) using `latexmk -pdf` with a full TeX Live installation.

## Formal proof of the six simple roots

[SixRoots.lean](SixRoots.lean) proves `WakhareSix.wakhare_31_30`. The unique positive $a$ satisfying $a^{30}(1+a)=1$ gives exactly six roots in $(0,1)$, each with nonzero derivative.

* [SixSource](SixSource.lean) starts from the double sum in (1.3) and the formula (1.4) of Wakhare. It clears the denominators using $31!$. [SixLower](SixLower.lean) and its imports prove the seven strict signs and apply the intermediate value theorem.
* [UpperDigits](UpperDigits.lean) proves the coefficient extraction rule. [UpperCodes](UpperCodes.lean) and [UpperCheck](UpperCheck.lean) certify the size bounds and 1,831 signs from the coefficient formula using 2,048-bit blocks. In increasing order of degree the changes are at 407, 446, 556, 701, 893 and 1379.
* [UpperSigns](UpperSigns.lean) applies Descartes' rule. [UpperTransform](UpperTransform.lean) and [SixUpper](SixUpper.lean) transfer the bound by $y=1/x-1$. [SixSimple](SixSimple.lean) proves that equality forces simplicity in the original variable.
* The [axiom audit](AuditSixRoots.lean) covers 68 public theorems. Their dependencies are subsets of `propext`, `Classical.choice` and `Quot.sound`. All 14 proof modules passed `leanchecker`. The full classification and asymptotics have written proofs.

Use Lean 4.31.0 and [Mathlib fabf563](https://github.com/leanprover-community/mathlib4/tree/fabf563a7c95a166b8d7b6efca11c8b4dc9d911f). Starting in this directory with the Mathlib build and its dependencies already on `LEAN_PATH`, the POSIX shell commands are

```sh
set -e
export LEAN_PATH=".:${LEAN_PATH}"
modules="SixSource LowBounds LowEval LowSigns SixLower UpperDigits UpperCodes UpperCheck UpperSigns UpperTransform SixUpper SixSimple SixCount SixRoots"
for mod in $modules
do
  lean -DautoImplicit=false -o "$mod.olean" "$mod.lean"
done
lean -DautoImplicit=false AuditSixRoots.lean
for mod in $modules
do
  leanchecker "$mod"
done
```

The manuscripts, Lean sources and verification programs were developed with AI assistance.
