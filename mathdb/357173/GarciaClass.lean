import Proof
import Problem357173Reduction

/-!
# Garcia's paired sum and the quarter sum in terms of class numbers

Proof.lean is TheSil's independent complete-residue theorem, available at
https://github.com/TheSil/mse_4654032/tree/53060445304b883229d9d3bf3dd05d8b14dfd972
and not reproduced here. We use its unconditional theorem
SquareResidue.closed_formula. All floor sums in this file are defined in
Problem357173Pair.lean, with natural-number division and integer square roots.
-/

namespace Principia.MathDB.Problem357173
open SquareResidue

/-- Each term is h(Δ)/w(Δ), including Δ = -3 and Δ = -4. -/
noncomputable def classSum (p : ℕ) : ℝ :=
  ∑ c ∈ discriminantDivisors p, classRatio (-(c : ℤ))

theorem classSum_nonneg (p : ℕ) : 0 ≤ classSum p := by
  unfold classSum
  refine Finset.sum_nonneg (fun c _ => ?_)
  unfold classRatio
  positivity

/-- Exact signed error. There is no primality, squarefreeness, or
class-number hypothesis. The two natural square-root sums are rounded
individually. -/
theorem paired_class_formula (n p M : ℕ) (hn : 4 ≤ n) (hp : p+1 = 4*n)
    (hM : M = n^2/p) :
    ((M : ℝ)*p+2*n)/3 - (firstFloors p M + (secondFloors p M : ℝ)) =
      ((n%4 : ℕ) : ℝ)*((n : ℝ)-1)/6 + (1+(epsilon p : ℝ))/2 + classSum p := by
  let _ : NeZero p := ⟨by omega⟩
  exact paired_reduction n p M (classSum p) hn hp hM (closed_formula p)

/-- In particular, the proposed main term always exceeds the sum. -/
theorem paired_strict (n p M : ℕ) (hn : 4 ≤ n) (hp : p+1 = 4*n)
    (hM : M = n^2/p) :
    3*(firstFloors p M + secondFloors p M) < M*p+2*n := by
  have h := paired_class_formula n p M hn hp hM
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hr : 0 ≤ ((n%4 : ℕ) : ℝ)*((n : ℝ)-1)/6 :=
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hn')) (by norm_num)
  have he : 0 ≤ (epsilon p : ℝ) := by positivity
  have ht : (3 : ℝ)*(firstFloors p M + (secondFloors p M : ℝ)) < (M : ℝ)*p+2*n := by
    linarith [classSum_nonneg p]
  exact_mod_cast ht

/-- The quarter sum identity, valid for every positive modulus, with the
centering of Chamberland and Dilcher. -/
theorem quarter_class_formula (p : ℕ) (hp : 0 < p) :
    (firstFloors p (p/4) : ℝ) - ((p : ℝ)^2-1)/12 =
      ((p : ℝ)-1)*(1-((p%4 : ℕ) : ℝ))/8 + ((Nat.floorRoot 2 p : ℝ)-1)/4
        - (if p%2 = 0 then 1/8 else 0) + (if p%4 = 0 then 1/2 else 0) - classSum p := by
  let _ : NeZero p := ⟨hp.ne'⟩
  exact quarter_reduction p (classSum p) hp (closed_formula p)

end Principia.MathDB.Problem357173
