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

## Finite checks

Run from this directory with Python 3.10 or later and no extra packages. Leave assertions enabled.

```sh
python check_ensembles.py
python check_lengths.py --max-n 12
python check_norms.py
```

* [Supernorm checks](check_ensembles.py) use exact fractions for six parameter settings, including distinct parts, shifted prime indices and square powers. They also check the first 100 logarithmic-derivative coefficients for the original weights.
* [Length checks](check_lengths.py) test the deletion maps, all residual masses, compulsory-copy events and the removed geometric factor. The command above covers 78 pairs of size or perimeter and length.
* [Norm checks](check_norms.py) test the first 45 beta-integral coefficients against a product recurrence. Independent enumeration checks every output weight of the first-crossing rule through perimeter 10 at three exponents and three tilt parameters, including the all-ones branch.

All three papers are written proofs. The exact finite checks cover selected identities. The limiting assertions use the analytical arguments in the papers. AI assistance was used. No Lean or Comparator verification is claimed for these papers.

Each TeX file is self-contained and can be built with `latexmk -pdf` in a full TeX Live installation, including New TX and Source Sans Pro.
