# Fixed size, perimeter and largest part · MathDB 359710 and 359712

The [perimeter solution](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-359710/mathdb-359710-solution.tex) and [size solution](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-359712/mathdb-359712-solution.tex) already give the two leading equivalents. This directory addresses their eight follow-up tasks and the ordinary-norm perimeter question from [Lagarias and Sun, Appendix A](https://doi.org/10.1007/s11139-024-00893-8).

## Results and reading order

1. [The first differences between three reciprocal supernorm statistics](Ensembles.pdf) · [Source](Ensembles.tex). Write S, P and M for size, perimeter and largest part, and W for the corresponding reciprocal supernorm sum. The paper proves the eventual order W_S > W_P > W_M and
   $$W_S(n)-W_P(n)\sim\frac{\pi^2 e^\gamma}{12n\log^2 n}.$$
   It also gives the cumulative differences, an exponent at which the pointwise sums cross, and the distribution after deleting one largest part. Page 19 locates the answer to each source task.
2. [Reciprocal supernorms at every length](Lengths.pdf) · [Source](Lengths.tex). For fixed length ℓ ≥ 2 the size sum exceeds the perimeter sum once n − ℓ is sufficiently large, uniformly in ℓ. The relative difference has two leading contributions, with a transition over a bounded number of lengths. A truncated Poisson law describes the number of non-one parts, after removing a largest part, in total variation even in rare length slices. Section 4 uses the estimates of the first paper.
3. [The norm of a partition at fixed perimeter](Norms.pdf) · [Source](Norms.tex). This independent note uses the **ordinary** norm N, the product of the parts. The sum of 1/N at perimeter n is
   $$n-\log n-\gamma+\frac{\log n+\gamma+1/2}{n}+O(\log^2 n/n^2).$$
   Theorem 1 gives all orders. For weights N to the power −β, a first-crossing representation gives an exact rejection sampler with mean trial count tending to one when $0\le\beta<1$ and $n^{1-\beta}\to\infty$. The paper determines three transition windows and the local profile at the edge of the largest-part law.
4. [Partition statistics and short intervals between primes](Fractional.pdf) · [Source](Fractional.tex). This paper studies fractional powers of the reciprocal supernorm. For either multiplicity convention (unrestricted or distinct), an eventual strict comparison of perimeter with maximum **for every** $1/2<\beta<1$ is equivalent to subpolynomial gaps between consecutive primes. A separate equivalence relates normal fluctuations of the largest part at fixed perimeter to counts of primes in short intervals. Both equivalences are proved. The prime conjectures remain open. The paper gives unconditional ranges, an unconditional profile at fixed perimeter and joint limit laws at fixed size.
5. [The sharp range of the conditioning error for random partitions](Variation.pdf) · [Source](Variation.tex). The fixed-size probability problem has a further extension. Given any deterministic selection of part sizes, how far is the joint law of their multiplicities from the independent tilted counts? At a fixed limiting variance share $\rho\in(0,1)$ the exact set of limiting total variation distances is
   $$[F_1(\rho), F_D(\rho)],\qquad D=\lfloor 1/(1-\rho)\rfloor.$$
   Theorem 1 gives the functions explicitly and the first page plots the range. At $\rho=1/2$ it is approximately $[0.166064,0.533231]$. In the uniform model, observing all odd part sizes gives the upper end. Omitting the count of ones gives the lower end. The proof includes distinct parts, fixed caps on multiplicities and nonincreasing regularly varying weights with index in $(-1,0]$, including the fractional supernorm weights above.

## Finite checks

Run from this directory with Python 3.10 or later and no extra packages. Leave assertions enabled.

```sh
python check_ensembles.py
python check_lengths.py --max-n 12
python check_norms.py
python check_fractional.py --max-n 10 --illustrate
python check_variation.py --max-n 7 --illustrate
```

* [Supernorm checks](check_ensembles.py) use exact fractions for six parameter settings, including distinct parts, shifted prime indices and square powers. They also check the first 100 logarithmic-derivative coefficients for the original weights.
* [Length checks](check_lengths.py) test the deletion maps, all residual masses, compulsory-copy events and the removed geometric factor. The command above covers 78 pairs of size or perimeter and length.
* [Norm checks](check_norms.py) test the first 45 beta-integral coefficients against a product recurrence. Independent enumeration checks every output weight of the first-crossing rule through perimeter 10 at three exponents and three tilt parameters, including the all-ones branch.
* [Fractional-power checks](check_fractional.py) verify the exact ensemble formulas in 60 rational test cases, with 3,498 perimeter partitions, 540 size partitions and 324 slices at fixed maximum and length. The optional illustration separately computes the floating-point saddle table at exponent 1/2.
* [Conditioning checks](check_variation.py) compare the distances for observed vectors and observed sums by exact rational arithmetic in 84 finite models covering all 3,048 choices of observed set. The optional illustration separately evaluates nine finite-size examples for uniform partitions. The finite identities need no regular variation hypothesis.

All five papers are written proofs. The exact finite checks cover selected identities. The limiting assertions use the analytical arguments in the papers. AI assistance was used. No Lean or Comparator verification is claimed for these papers.

Each TeX file is self-contained and can be built with `latexmk -pdf` in a full TeX Live installation, including New TX, Source Sans Pro and TikZ.
