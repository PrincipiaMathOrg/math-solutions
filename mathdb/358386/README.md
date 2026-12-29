# MathDB 358386 · Unimodal and log-concave cyclotomic products

[The source note](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-358386/mathdb-358386-solution.tex) disproves Conjecture 48 of [Billey and Swanson](https://arxiv.org/pdf/2305.07620v3#page=33) in degree 66. Its four proposed follow-up questions concern minimality, the four factors, enumeration of generators and growth. These are the questions addressed here.

A basic cyclotomic generating function is monic with constant coefficient one, has nonnegative integer coefficients and has only roots of unity as roots. Write $U$ for the unimodal class and $L$ for the log-concave class without internal zeros. An atom is a nonunit with no decomposition into two nonunits of the chosen class. An exclusion of prime indices means no factor $\Phi_p$ for any prime $p$. Prime-power indices such as $4,9,25$ are allowed.

## Direct answers

| Task | Result | Where to start |
| --- | --- | --- |
| 2. Minimum degree | Exactly three minimizers in degree **60**. Two independent exhaustive searches give all 24 products through degree 66. | [Atoms, Theorem 1 and Section 2](Atoms.pdf#page=1) |
| 3. Which quadruples work? | An exact test using 36 preceding coefficients, finite bounds on each coordinate fiber, and an effective classification of **all** the multiples on any given ray. The latter set is either just zero or a computable numerical semigroup. | [Cones, Sections 2–3](Cones.pdf#page=2) |
| 4. All generators through a bound | Use a ranked binomial transform on the lower set of exponent vectors. The general cost is its size times a polynomial in the bound. For $U$, $L$ and the full nonnegative monoid $\Phi^+$ this is $A_D^{1+o(1)}$ bit operations in terms of the number of generators listed. | [Atoms, Theorem 2](Atoms.pdf#page=7) |
| 5. Growth | If $N(D)$ counts the nonconstant members of $U$ through degree $D$ excluding prime indices, then $\log N(D)\sim\sqrt{105\zeta(3)D}/\pi$. | [CyclotomicGrowth, Theorem 1 and (2)](CyclotomicGrowth.pdf#page=1) |

The last result holds already in **exact even degree** for both $U$ and $L$, for elements and for atoms. With all indices allowed it holds in every sufficiently large degree. For odd degree the construction needs only one copy of $\Phi_2$ among all prime indices. This gives the leading term for the logarithms in Problem 49 of Billey and Swanson and addresses the corresponding growth and algorithm questions for $U,L$ in Problem 50. It does not give a multiplicative equivalent for the counts themselves.

## Atoms with arbitrary nonnegative factors

[PositiveAtoms, Theorems 1 and 7](PositiveAtoms.pdf#page=1) extends the same leading logarithmic term to the atoms of the full nonnegative monoid $\Phi^+$ ([A361441](https://oeis.org/A361441)). These are the minimal generators in the other part of Problem 50. An atom in a narrower class might split into nonnegative factors with gaps. Here the proof rules out every such split.

In exact degree $D$ the result holds even with **any fixed multiplicity** $\ell$ at $-1$ on the parity $D\equiv\ell\bmod 2$, with positive coefficients throughout and a strict interior local minimum. See [Section 14](PositiveAtoms.pdf#page=23). The proof finds a coefficient near a quadratic zero of one limiting parity density. A convolution argument excludes two factors of comparable variance, and a test with compact Fourier support excludes a smaller factor. For the full monoid this also gives the stated bound on the cost of listing the generators. The results leave finer count asymptotics and a structural classification open.

## Further results

* The first log-concave example excluding prime indices has degree **110**. The first strict one has degree **116**. Both are unique. There are 16,711 log-concave products through degree 144, including 8,334 strict ones. See [Atoms, Section 3](Atoms.pdf#page=4).
* In the four-index family $\Phi_4^a\Phi_9^b\Phi_{25}^c\Phi_{30}^d$, the original example is the first nonconstant unimodal one. The first log-concave ones in this family occur in degree 144.
* [Cones, Theorem 3](Cones.pdf#page=10) proves a common limiting fraction strictly between **0.74203 and 0.74281** for unimodality and log-concavity among all four-index tuples. The number of unimodal products missing log-concavity through degree $D$ is $D^{7/2}/3150+O(D^3\log D)$. In exact even degree $D$ it is $D^{5/2}/450+O(D^2\log D)$. See [Section 11](Cones.pdf#page=25) for the rational volume certificate.
* In each of $U,L$ the four-index family has $\Theta(D^3)$ atoms through degree $D$. In $L$, for linear coefficient exactly $d$, the element count is $V_*d^{10}+O(d^9)$ and the atom count is $\Theta(d^9)$. [Cones, Sections 7–8](Cones.pdf#page=13) give the results and the exhaustive list counts through $d=7$.
* For fixed $d\ge1$, $a$ large and $0\le b,c\le C\log a$ with fixed $C$, [Cones, Theorem 6](Cones.pdf#page=19) gives an eventual criterion. Exclude $d=1,b=0$. Then compare $3^b5^c$ with $4a+256d+4$, multiplying the left side by three when $a+b$ is even. This is an asymptotic theorem. The recurrence remains valid for all finite inputs.


## What Lean proves

Use Lean 4.31.0 with [Mathlib fabf563](https://github.com/leanprover-community/mathlib4/tree/fabf563a7c95a166b8d7b6efca11c8b4dc9d911f).

* [Lists.lean](Lists.lean), [Orders.lean](Orders.lean) and [Rows.lean](Rows.lean) identify the coefficient tables with actual cyclotomic polynomials over the integers.
* [Shape.lean](Shape.lean) defines `CycloData.Example`. Its fields include the orders of all complex roots, exclusion of every prime index, support, reciprocity and the requested coefficient inequalities.
* [Small.lean](Small.lean) and [Large.lean](Large.lean) verify all six displayed products in [Atoms, Sections 1–3](Atoms.pdf). [Atoms.lean](Atoms.lean) and [Witnesses.lean](Witnesses.lean) give the splitting obstructions and their consequences. In particular `CycloData.three_unimodal_examples` certifies three distinct examples and `CycloData.strictly_concave_example` certifies the strict one.
* [AuditWitnesses.lean](AuditWitnesses.lean) prints the dependencies of all 45 public theorems. These were subsets of `propext`, `Classical.choice` and `Quot.sound`. All eight proof modules passed `leanchecker`.

The minimum exclusions and uniqueness counts use the external exhaustive searches below. The analytic and complexity results have written proofs.

In a fresh directory with Mathlib and its dependencies on `LEAN_PATH`, the POSIX shell commands are

```sh
set -e
export LEAN_PATH=".:${LEAN_PATH}"
for module in Lists Orders Shape Rows Small Large Atoms Witnesses
do
  lean -DautoImplicit=false -o "$module.olean" "$module.lean"
done
lean -DautoImplicit=false AuditWitnesses.lean
for module in Lists Orders Shape Rows Small Large Atoms Witnesses
do
  leanchecker "$module"
done
```

## How to reproduce the finite results

Use Python 3.10 or later with the standard library. Run the commands in this folder. The programs use explicit checks that remain active with `python -O`.

### Minimum and fixed-linear searches

```sh
python -X utf8 check_censuses.py --full --jobs 4
```

This compares the lists of [cyclotomic_census.py](cyclotomic_census.py) and [prefix_census.py](prefix_census.py) through degree 66. It also compares [fixed_linear.py](fixed_linear.py) with [linear_independent.py](linear_independent.py) for the four-index family in $L$ at every linear coefficient $1\le d\le7$. These are **entire sections**, with no input degree cutoff. They contain 508,497 products in total, of which 451,409 are strict. All are atoms in $L$ by the lower bound $d\ge4$ for nonunits in the family and unique cyclotomic factorization. Without `--full` the comparison stops after $d=4$.

The log-concave minimum searches allow every composite index within the degree budget. Use a C++17 compiler supporting `__int128`, for example GCC on x86-64 Linux.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror lcc_census.cpp -o census
g++ -std=c++17 -O3 -Wall -Wextra -Werror lcc_division.cpp -o division
./census 144 > primary144.txt
./division > secondary116.txt
python -X utf8 check_lcc.py primary144.txt secondary116.txt
```

The [first search](lcc_census.cpp) uses a logarithmic derivative. The [second](lcc_division.cpp) uses monic division and direct multiplication. [The checker](check_lcc.py) compares all twelve results through degree 116, then recomputes the coefficients and curvature tests for all 16,711 hits of the first search through degree 144. [Atoms, Section 3](Atoms.pdf#page=4) supplies the pruning and integer bounds.

### Enumeration, membership and further checks

```sh
python -X utf8 ranked_atoms.py 18 --check
python -X utf8 ranked_atoms.py 24
python -X utf8 ranked_atoms.py 18 --class positive --no-prime --check --list
python -X utf8 four_factors.py test 7 4 1 1
python -X utf8 four_factors.py ray 2 2 1 1
python -X utf8 four_factors.py ray 0 1 1 5
python -X utf8 check_family.py
python -X utf8 check_volume.py
python -X utf8 check_growth.py
python -X utf8 check_positive.py
```

[The ranked algorithm](ranked_atoms.py) uses `--class unimodal --no-prime --list` for Task 4. Its full table grows rapidly. Near the minimum use the smaller-memory alternative in [Atoms, Section 5](Atoms.pdf#page=9). The option `--check` adds a direct divisor check and is meant for small bounds.

[The ray algorithm](four_factors.py) returns the generators 2 and 5 for $(2,2,1,1)$ and a rational obstruction for $(0,1,1,5)$. The algebraic witness search proves termination and can be very slow. [The family tests](check_family.py) compare finite instances with direct coefficient expansions. [The volume certificate](check_volume.py) checks 183 inner products and 100 supporting inequalities and computes both bounding volumes with rational arithmetic. [The growth checks](check_growth.py) verify arithmetic identities and bounds used in the proof.

[The nonnegative atom checks](check_positive.py) verify the angular expansion and convexity bound, the moment and dilation identities on finite ranges, 131,553 states of the variance adjustment, and nine explicit atoms for $\ell=0,\ldots,8$ by testing every proper nontrivial divisor. For example $\Phi_3^5\Phi_{10}^3$ in degree 22 has central coefficients $29,3,29$ and $(1+z)^2\Phi_3^{11}\Phi_{10}^{10}$ in degree 64 has $46665,20860,46665$. The analytic arguments are in the manuscripts.

Each PDF has a standalone source. Run `latexmk -pdf` on [Atoms.tex](Atoms.tex), [Cones.tex](Cones.tex), [CyclotomicGrowth.tex](CyclotomicGrowth.tex) or [PositiveAtoms.tex](PositiveAtoms.tex) to rebuild it. The notes, proof files and programs were developed with AI assistance.
