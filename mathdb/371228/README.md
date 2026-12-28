# MathDB 371228 · Maximal zero runs in floor differences

[Chamberland and Dilcher, Conjecture 2](https://cs.uwaterloo.ca/journals/JIS/VOL29/Dilcher/dilcher24.pdf) asks for disjoint strings of zeros. [The archived solution](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-371228/mathdb-371228-solution.tex) gives the reflection formula at odd scales and its inverse. See also [the existing formal statement and proof of the original conjecture](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S1/Digit/AlternatingFloorSqrtZeroBlocks.html).

The starting point here is that the strings are maximal. This lets us count actual runs of each length, keep track of both parities and ask when other powers allow the same assignment.

## Direct answers to Tasks 2–5

Start with [Runs](Runs.pdf) and [PowerRuns](PowerRuns.pdf). They contain the direct answers. The other notes pursue questions about the resulting counts.

Write $D_j=\lfloor\sqrt{nj}\rfloor-\lfloor\sqrt{n(j-1)}\rfloor$. The original list consists of the even-indexed entries. A run is maximal within its parity.

| Task | Result | Proof |
| --- | --- | --- |
| 2. How many even-indexed zeros are there for odd $n$? | The count is $n/8+O(\sqrt n\log(2n))$. At every odd $n$ the absolute error is at most $1+2\sqrt n(1+\log n)(2+\log n)$. | [Runs, Theorem 6](Runs.pdf#page=8) |
| 3. What are the lengths and their multiplicities? | Each $D_j\ge2$ supplies one maximal run of length $D_j-1$ in parity $n+j+1\bmod2$. The inverse, exact counts, periodic corrections for the two parities combined, maximum and all ties include square endpoints. | [Runs, Theorems 1 and 3–5](Runs.pdf#page=2) |
| 4. What changes for even $n$? | The two parities supply each other's runs. The even-indexed zero count exceeds the surplus at even indices unless $n=2\cdot4^i$ with $i\ge0$, when they agree. | [Runs, Theorem 7](Runs.pdf#page=10) |
| 5. Which profiles admit a reflected partition? | For a fixed nondecreasing $C^1$ profile with the prescribed endpoints, even the approximate matching of Theorem 8 forces $F(1-t)=1-2t+F(t)$. With strict increase this identity suffices. Convexity gives maximality. Polynomial examples exist in every positive even degree. | [Runs, pp. 13–19](Runs.pdf#page=13) |
| 5. What about pure powers, even allowing different assignments? | For every fixed real $d>1$ other than 2, a first request eventually exceeds any available run for the staircase $\lceil k^d/n^{d-1}\rceil$. The longest run is bounded for $1<d<2$ and has order $\sqrt n$ for $d\ge2$. For fixed integer $d\ge3$ there is an exact search in logarithmically many integer operations. | [PowerRuns, Theorems 1 and 4](PowerRuns.pdf#page=2) |

The hypotheses about profiles and matching matter. These results do not classify arbitrary varying functions or assignments that split a request into several strings.

## Further results about the counts

**Length varies with the scale.** [RunLengths](RunLengths.pdf) proves that the number of distinct lengths in the original parity is asymptotic to $0.922896628554967081\ldots\,n^{1/3}$. Counting both parities together gives $1.154770028069547613\ldots\,n^{1/3}$. Theorem 1 gives a power saving, the counts with any fixed minimum multiplicity, and a version for rounded power differences. [Parabolas](Parabolas.pdf) gives a joint non-Gaussian limit for neighboring multiplicities when the length moves below this scale. Its distributional and moment results use different ranges on [p. 2](Parabolas.pdf#page=2).

**A fixed list of lengths, with the scale varying.** Put $b_k=(B_k(n)-n/[4k(k+1)(k+2)])/\sqrt n$, where $B_k(n)$ counts runs of exactly $k$ zeros. The following results use odd $n$.

* [Fluctuations, Theorems 1–2](Fluctuations.pdf#page=2) treats the joint errors of the zero count, the total run count and $b_1,\ldots,b_r$. It also covers Garcia's statistic on $n\equiv3\bmod4$. The limiting density is smooth and positive everywhere. In any admissible fixed progression there are at least $X^{1-o(1)}$ hits per target to within $C\log\log X/\log X$ on every sufficiently large interval $(X,2X]$. The target radius is $c\log\log\log X$ jointly and $c\log\log X$ for any one unit projection. Samples include primes and integers with fixed prime-power exclusions.
* [JointExtremes, Theorems 1–3](JointExtremes.pdf#page=2) obtains the **larger joint radius** $c\log\log X$ for $(b_1,\ldots,b_r)$ without the two totals, including on all odd primes. It gives double exponential bounds on the joint density at each point of large norm. The first block allows, in particular, the class $-1$ on the odd part of the modulus. Every admissible progression allows sufficiently late fixed blocks of $r$ lengths. The proof uses the conditional normal approximation and arithmetic transfer of *Fluctuations*.
* The number of lengths, local restrictions and progression are fixed before the limit. In the late-block result the starting length is also fixed. These estimates are per target and give sufficient radii, with no claim of optimal precision.

**Varying the length after taking its limiting mean.** Write $\nu_k$ for the limit of the sample mean of $b_k$ at fixed $k$.

* [RunBias, Theorems 1–2](RunBias.pdf#page=2) gives positive $\nu_k$ for unrestricted odd integers, sign reversals at the $k^{-5/2}$ scale on odd squarefree integers and primes, and two smoothed estimates each equivalent to the Riemann hypothesis. The equivalences do not establish either estimate.
* [ChangingScale](ChangingScale.pdf) counts exceedances at moving thresholds for fixed power exclusions, including the transition between two normalizations and a certificate for the constants at exponent two.
* [PrimeBias](PrimeBias.pdf) studies the limiting prime means as the length varies. **The full arithmetic limit in Theorem 1 uses Input C** on [p. 2](PrimeBias.pdf#page=2), an all-orders affine Liouville correlation statement. Its cited proof and hypothesis chain have not been independently verified here. [Proposition 5](PrimeBias.pdf#page=8) and [Corollary 7](PrimeBias.pdf#page=27) state the results with weaker inputs. The laws of the model itself, recovery of the odd residues, and the bounds $4.04127595<A(-1)\le M<4.10$ do not use Input C. The point $-1$ is a strict local maximum. Equality $A(-1)=M$ is open here.

The analytic papers specify all inputs. The quadratic estimates in [Jumps, Lemmas 2–3](https://github.com/osvo/math-solutions/blob/b9682e3e51faf28fe457ed701c16d2a2186018fc/mathdb/357172/Jumps.pdf#page=5) and the [complete-residue formula of Sil](https://math.stackexchange.com/a/5141323) are used where indicated. The direct answers in the first table, *Fluctuations* and *JointExtremes* do not require Input C.

## Formal scope

The modules use Lean 4.31.0 with [Mathlib fabf563](https://github.com/leanprover-community/mathlib4/tree/fabf563a7c95a166b8d7b6efca11c8b4dc9d911f).

* [Blocks.lean](Blocks.lean) gives the general staircase reflection, bijection with omitted levels, inverse and parity rules.
* [Maximal.lean](Maximal.lean) proves the maximality criterion and uniqueness of the source.
* [Squares.lean](Squares.lean) specializes to natural square roots. See `Blocks.Square.partition`, `run_bounds`, `run_maximal`, `inverse_formula` and `odd_block` in that namespace.
* [AuditSquares.lean](AuditSquares.lean) checks all 48 public theorems. Their dependencies are subsets of `propext`, `Classical.choice` and `Quot.sound`. The three proof modules passed kernel replay with `leanchecker`. The estimates, classification by class numbers and probability results are written proofs.

In a fresh directory with Mathlib and its dependencies already on `LEAN_PATH`, the POSIX shell commands are

```sh
set -e
export LEAN_PATH=".:${LEAN_PATH}"
for module in Blocks Maximal Squares
do
  lean -DautoImplicit=false -o "$module.olean" "$module.lean"
done
lean -DautoImplicit=false AuditSquares.lean
for module in Blocks Maximal Squares
do
  leanchecker "$module"
done
```

## Reproducing the finite checks

Use Python 3.10 or later with the standard library. Run in this directory, keeping the two last checkers together. The first two commands test the direct answers. The two plot commands emit the TikZ coordinates on the opening pages of *PowerRuns* and *RunLengths*.

```sh
python -X utf8 check_runs.py
python -X utf8 check_powers.py --full
python -X utf8 parabola_check.py
python -X utf8 spectrum_count.py
python -X utf8 check_multiplicity.py --full
python -X utf8 check_parabolas.py --full
python -X utf8 check_bias.py --full
python -X utf8 check_large_bias.py --full
python -X utf8 check_bias_scales.py --full
python -X utf8 check_prime_bias.py --full
python -X utf8 check_prime_slices.py
python -X utf8 check_prime_centre.py --full
python -X utf8 check_fluctuations.py
python -X utf8 check_joint_extremes.py
python -X utf8 check_powers.py --plot
python -X utf8 parabola_check.py --plot
```

The full large-bias check tests $2^{26}$ intervals for each of two examples. Without `--full` it only checks a prefix. The full prime-bias and center checks include the integer bounds for the tail and rounding errors. The plots and illustrative averages in *Parabolas* use floating point. The finite checks do not prove the limit theorems.

Each PDF has a self-contained TeX source with the same basename. To rebuild, run `latexmk -pdf` on [Runs.tex](Runs.tex), [PowerRuns.tex](PowerRuns.tex), [RunLengths.tex](RunLengths.tex), [Parabolas.tex](Parabolas.tex), [RunBias.tex](RunBias.tex), [ChangingScale.tex](ChangingScale.tex), [PrimeBias.tex](PrimeBias.tex), [Fluctuations.tex](Fluctuations.tex) or [JointExtremes.tex](JointExtremes.tex). These manuscripts, formal proofs and programs were developed with AI assistance.
