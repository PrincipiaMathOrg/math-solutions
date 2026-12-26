# Gaussian products with independent shifts

The [note](Gaussian.pdf) and its [source](Gaussian.tex) address the [original Principia write-up](../../site-backup/mathdb-358005/mathdb-358005-solution.tex). Its proof of the diagonal case is the starting point. The new argument allows independent indices, works directly with partition pairs, and determines the exact support.

## Results and scope

* The [Lean module](../Principia/MathDB/Problem358005.lean) proves the original propositions PascalMinorNonneg and Conjecture15 without additional hypotheses. The proof uses row recursion, Gaussian Vandermonde and a flag identity.
* In the same namespace, shiftedD_iff proves that the generalized difference has nonnegative coefficients exactly when k ≤ t, for 0 ≤ k,t ≤ a < b. The theorem shiftedD_negative identifies a coefficient of −1 if t < k.
* The written proof gives a size-preserving injection, describes unused pairs, and proves full support with endpoint coefficients one whenever the difference is nonzero and nonnegative. This covers Tasks 2 and 4 and a family in Task 5. The injection and support theorem are not formalized here.
* No claim is made about unimodality, a classification for unrestricted triples, or a Comparator result.

## Local checks

From mathdb with the repository's dependencies already installed, run the following commands.

    lake build Principia.MathDB.Problem358005
    python 358005/check_axioms.py
    python 358005/verify_gaussian.py

The module built locally with Lean v4.31.0 and Mathlib fabf563a7c95a166b8d7b6efca11c8b4dc9d911f. All 45 named declarations passed the axiom check against propext, Classical.choice and Quot.sound. The script inserts queries into a temporary copy so that private helper names are visible. This checks the declared results and their dependencies. It does not compare their statements against an independently encoded challenge.

The Python checks use the standard library. They tested both directions of the word map on 126 parameter sets through b = 6, including 14,910 input pairs, and evaluated 6,936 polynomial cases through b = 16 using integer arithmetic. The finite tests complement the proofs.

To rebuild the PDF, run latexmk -pdf Gaussian.tex from this directory with TeX Live. The note and formalization were developed with AI assistance. The previous module and manuscript are credited in the source files.
