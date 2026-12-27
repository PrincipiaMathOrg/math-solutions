# MathDB 357172 · Quadratic jumps and polynomial residues

[Garcia, Conjecture 6.5](https://arxiv.org/abs/2301.02951v1) asks for the first-order jump density along primes. [Principia's archived solution](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-357172/mathdb-357172-solution.tex) proves that limit for all integers. The two papers below treat the follow-up questions. They can be read separately.

| Question | Result and scope |
| --- | --- |
| 2 · Uniform error | [Jumps, Sections 2–3](Jumps.pdf#page=4) gives an absolute bound of order √q log(2q) for the error in the count, with q = 4n − 1. |
| 3 · Large fluctuations | [Jumps, Sections 6–11](Jumps.pdf#page=13) gives three distinct laws, explicit means and valuation factors, smooth densities, double-exponential bounds for both tails, and positive and negative extremes even for primes. It separates the contribution of every frequency gcd and includes families with prescribed square part. The sharp maximal order on pure prime powers remains open here. |
| 4 · General proportions | [Residues, Section 8](Residues.pdf#page=19) gives the density as an explicit integral, for both wrapped residues and linear thresholds. It treats changing intervals, ties and the exceptional case of a limiting distribution on lines. |
| 5 · Higher degrees | [Residues, Sections 1–7](Residues.pdf) characterizes equidistribution over arbitrary sequences of moduli. It gives a discrepancy estimate uniform over polytopes with a bounded number of faces, classifies all limiting measures and tests which can occur for graphs. |

## Main statements

* [Three limit laws for Garcia's quadratic-residue jumps](Jumps.pdf) · [TeX source](Jumps.tex). For the error divided by √q, every nonempty open interval has a positive limiting frequency among all q = 4n − 1, among squarefree q and among prime q. The three laws have means in strictly increasing order from prime to squarefree to unrestricted. In every sufficiently large dyadic interval both signed extremes are at least of order log log X after normalization. Section 10 uses Gallagher's prime number theorem and accounts for a possible exceptional character.
* [Polynomial residues in moving polytopes](Residues.pdf) · [TeX source](Residues.tex). Let ρ be the shortest nonzero integer relation on the nonconstant coefficient vectors modulo q, in the sup norm. For fixed dimensions, degree at most d in each variable and a fixed bound on the number of faces, the discrepancy is at most a constant times ρ^(−1/d+ε) for each ε > 0. The power 1/d is sharp. The approximation by cosets in Section 5 retains the actual offsets, which is important when a face carries positive limiting mass.

## Checks

Run with Python 3.10 or later, using only the standard library.

```sh
python check_jump_terms.py
python check_centers.py
python check_residues.py
```

* [check_jump_terms.py](check_jump_terms.py) checks the two floor sums, the signed identity through n = 4000, and 756 divisor filters using integer arithmetic. The final Gaussian projections at 103 and 199 are numerical sign checks.
* [check_centers.py](check_centers.py) compares 1,074 complete signed sums with the product in Lemma 7 of Jumps. It also tests the local factors and evaluates the special factor −9/7 exactly.
* [check_residues.py](check_residues.py) reproduces the two panels on page 1, tests examples of degrees one through six, and checks sublevel sets, frequency orders, moving ties and the finite graph criterion. Its comparisons use exact arithmetic.

The larger numerical illustration in Jumps is optional. Build [count_jumps.c](count_jumps.c) with an optimizing C11 compiler. Save its ASCII output and pass the file to [sample_jumps.py](sample_jumps.py).

```sh
cc -O3 -std=c11 count_jumps.c -o count_jumps
./count_jumps > counts.txt
python sample_jumps.py counts.txt
```

The default run enumerates all n from 4 through 400,000. It takes quadratic time in the cutoff. A smaller trial can use the compiler option `-DLIMIT=10000`. The full sample sizes are 399,997, 324,225 and 60,601. The observed means are approximately −0.14678, −0.15894 and −0.20365. The program also reports truncated estimates of the limiting means. The formulas for the limits are proved independently.

The figures are embedded in the TeX sources. With the listed packages installed, run `latexmk -pdf Jumps.tex` and `latexmk -pdf Residues.tex`. Both papers are AI-assisted mathematical arguments. The finite checks do not prove the analytic results, and no Lean or Comparator verification is claimed.
