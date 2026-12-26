/-
MathDB #358005 — the Amdeberhan–Callan Gaussian-product inequality.

With `B(n,r)` the Gaussian binomial `[n choose r]_q` (zero for `r > n`), the target is

    D_{a,b,k}(q) := B(a,k)·B(a+b,b−k) − B(b,k)·B(a+b,a−k)  ≥_q 0     for 0 ≤ k ≤ a < b,

where `P ≥_q 0` means `P ∈ ℕ[q]`, i.e. every coefficient is nonnegative.  This is Conjecture 4
(arXiv) / Conjecture 15 (journal, p. 1533) of Amdeberhan and Callan.  The write-up proves it by a
Gaussian Vandermonde expansion plus a subspace-intersection linearization, reducing to positivity
of two-by-two Gaussian Pascal minors `Δ_{a,b}(r,s) = B(a,r)B(b,s) − B(a,s)B(b,r)`, which it
settles by an explicit subset injection.

This module completes the two propositions in the original Principia development
and extends the comparison to independent indices k and t. The proof uses only
polynomial identities, including a simultaneous row recursion for Pascal minors.
The final theorem gives a sharp condition, with an explicit negative coefficient
when k > t. The support and the word injection are treated in the companion note.

Based on PrincipiaMathOrg/math-solutions, mathdb/Principia/MathDB/Problem358005.lean
at a1b33719539381f690f2658716ce496d796bd7c9, Apache-2.0. Modified to add the proofs.
Reference: T. Amdeberhan and D. Callan, Gaussian inequality, Rocky Mountain J. Math.
54 (2024), 1527–1534, Conjecture 15. See also arXiv:2304.03395, Conjecture 4.
-/
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Principia.MathDB.P358005

open Polynomial

/-! ## 1. The Gaussian binomial -/

/-- `qbin n r = [n choose r]_q`, by the q-Pascal recurrence
`B(n+1,r+1) = B(n,r) + q^{r+1} B(n,r+1)`. -/
noncomputable def qbin : ℕ → ℕ → Polynomial ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, r + 1 => qbin n r + (X : Polynomial ℤ) ^ (r + 1) * qbin n (r + 1)

@[simp] theorem qbin_zero_right (n : ℕ) : qbin n 0 = 1 := by cases n <;> rfl

@[simp] theorem qbin_zero_succ (r : ℕ) : qbin 0 (r + 1) = 0 := rfl

theorem qbin_succ_succ (n r : ℕ) :
    qbin (n + 1) (r + 1) = qbin n r + (X : Polynomial ℤ) ^ (r + 1) * qbin n (r + 1) := rfl

/-- The convention the write-up states in prose — `B(n,r) = 0` for `r > n` — is a theorem. -/
theorem qbin_eq_zero_of_lt : ∀ n r : ℕ, n < r → qbin n r = 0
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | n + 1, r + 1, h => by
      rw [qbin_succ_succ, qbin_eq_zero_of_lt n r (by omega),
        qbin_eq_zero_of_lt n (r + 1) (by omega)]
      ring

theorem qbin_self : ∀ n : ℕ, qbin n n = 1
  | 0 => rfl
  | n + 1 => by
      rw [qbin_succ_succ, qbin_self n, qbin_eq_zero_of_lt n (n + 1) (by omega)]
      ring

/-! ## 2. `≥_q 0`, and why it cannot be done in `ℕ[X]` -/

/-- `P ≥_q 0`: every coefficient is nonnegative.  The subtraction in `D_{a,b,k}` is why this is
stated over `ℤ[X]` — in `ℕ[X]` truncated subtraction would make the conjecture vacuous. -/
def NonnegCoeffs (P : Polynomial ℤ) : Prop := ∀ n, 0 ≤ P.coeff n

theorem nonneg_zero : NonnegCoeffs 0 := by intro n; simp

theorem nonneg_one : NonnegCoeffs 1 := by
  intro n
  rcases eq_or_ne n 0 with rfl | h
  · simp
  · simp [coeff_one, h]

theorem NonnegCoeffs.add {P Q : Polynomial ℤ} (hP : NonnegCoeffs P) (hQ : NonnegCoeffs Q) :
    NonnegCoeffs (P + Q) := by
  intro n
  rw [coeff_add]
  exact add_nonneg (hP n) (hQ n)

theorem NonnegCoeffs.mul {P Q : Polynomial ℤ} (hP : NonnegCoeffs P) (hQ : NonnegCoeffs Q) :
    NonnegCoeffs (P * Q) := by
  intro n
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hP x.1) (hQ x.2)

theorem nonneg_X_pow (k : ℕ) : NonnegCoeffs ((X : Polynomial ℤ) ^ k) := by
  intro n
  rw [coeff_X_pow]
  split <;> norm_num

/-! ## 3. Gaussian binomials have nonnegative coefficients -/

/-- **Every Gaussian binomial lies in `ℕ[q]`** — the base fact the whole positivity argument
rests on, straight from the recurrence. -/
theorem qbin_nonneg : ∀ n r : ℕ, NonnegCoeffs (qbin n r)
  | _, 0 => by rw [qbin_zero_right]; exact nonneg_one
  | 0, _ + 1 => by rw [qbin_zero_succ]; exact nonneg_zero
  | n + 1, r + 1 => by
      rw [qbin_succ_succ]
      exact (qbin_nonneg n r).add ((nonneg_X_pow (r + 1)).mul (qbin_nonneg n (r + 1)))

/-! ## 4. Boundary cases of Pascal minors -/

/-- `Δ_{a,b}(r,s) = B(a,r)B(b,s) − B(a,s)B(b,r)`. -/
noncomputable def PascalMinor (a b r s : ℕ) : Polynomial ℤ :=
  qbin a r * qbin b s - qbin a s * qbin b r

/-- The `r = s` case is identically zero. -/
theorem minor_eq_zero_of_eq (a b r : ℕ) : PascalMinor a b r r = 0 := by
  rw [PascalMinor]
  ring

/-- The `s > a` case: the subtracted product vanishes, so the minor is a product of Gaussian
binomials and is nonnegative for free. -/
theorem minor_nonneg_of_gt (a b r s : ℕ) (h : a < s) : NonnegCoeffs (PascalMinor a b r s) := by
  have hz : qbin a s = 0 := qbin_eq_zero_of_lt a s h
  have : PascalMinor a b r s = qbin a r * qbin b s := by
    rw [PascalMinor, hz]
    ring
  rw [this]
  exact (qbin_nonneg a r).mul (qbin_nonneg b s)

/-! ## 5. The conjecture -/

/-- The remaining range of the minor lemma (`r < s ≤ a`), which the write-up settles by an
explicit subset injection. Proved below by row recursion. -/
def PascalMinorNonneg : Prop :=
  ∀ a b r s : ℕ, a ≤ b → r ≤ s → NonnegCoeffs (PascalMinor a b r s)

/-- `D_{a,b,k}(q) = B(a,k)B(a+b,b−k) − B(b,k)B(a+b,a−k)`. -/
noncomputable def D (a b k : ℕ) : Polynomial ℤ :=
  qbin a k * qbin (a + b) (b - k) - qbin b k * qbin (a + b) (a - k)

/-- **Conjecture 15** (Conjecture 4 of the arXiv version). -/
def Conjecture15 : Prop :=
  ∀ a b k : ℕ, k ≤ a → a < b → NonnegCoeffs (D a b k)

open Finset

/-! ## 6. Pascal minors and flags -/

/-- Simultaneous row recursion expresses a minor as a nonnegative combination
of minors one row lower. Equal columns are removed before they can cross. -/
theorem pascalMinorNonneg : PascalMinorNonneg := by
  intro a
  induction a with
  | zero =>
    intro b r s _ hrs
    rcases hrs.eq_or_lt with h | h
    · rw [h, minor_eq_zero_of_eq]
      exact nonneg_zero
    · exact minor_nonneg_of_gt 0 b r s (by omega)
  | succ a ih =>
    intro b r s hab hrs
    rcases hrs.eq_or_lt with h | h
    · rw [h, minor_eq_zero_of_eq]
      exact nonneg_zero
    cases b with
    | zero => omega
    | succ b =>
      have ab : a ≤ b := by omega
      cases s with
      | zero => omega
      | succ s =>
        cases r with
        | zero =>
          have e : PascalMinor (a+1) (b+1) 0 (s+1) =
              PascalMinor a b 0 s + X^(s+1) * PascalMinor a b 0 (s+1) := by
            simp only [PascalMinor, qbin_zero_right, qbin_succ_succ]
            ring
          rw [e]
          exact (ih b 0 s ab (by omega)).add
            ((nonneg_X_pow _).mul (ih b 0 (s+1) ab (by omega)))
        | succ r =>
          have e : PascalMinor (a+1) (b+1) (r+1) (s+1) =
              (PascalMinor a b r s + X^(s+1) * PascalMinor a b r (s+1)) +
              X^(r+1) * (PascalMinor a b (r+1) s +
                X^(s+1) * PascalMinor a b (r+1) (s+1)) := by
            simp only [PascalMinor, qbin_succ_succ]
            ring
          rw [e]
          exact ((ih b r s ab (by omega)).add
            ((nonneg_X_pow _).mul (ih b r (s+1) ab (by omega)))).add
            ((nonneg_X_pow _).mul ((ih b (r+1) s ab (by omega)).add
              ((nonneg_X_pow _).mul (ih b (r+1) (s+1) ab (by omega)))))

/-- Count a two-step flag in either order, using the q-Pascal recurrence only. -/
theorem qbin_flag (n k d : ℕ) :
    qbin n k * qbin (n-k) d = qbin n (k+d) * qbin (k+d) k := by
  induction n generalizing k d with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [qbin_eq_zero_of_lt 0 (k+1+d) (by omega)]
      simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      cases d with
      | zero => simp [qbin_self]
      | succ d =>
        by_cases hk : n ≤ k
        · rw [show n+1-(k+1) = 0 by omega, qbin_zero_succ,
              qbin_eq_zero_of_lt (n+1) (k+1+(d+1)) (by omega)]
          ring
        have hdiff : n-k = n-(k+1)+1 := by omega
        have e₀ := ih k (d+1)
        have e₁ := ih (k+1) d
        have e₂ := ih (k+1) (d+1)
        rw [show k+(d+1) = k+1+d by omega] at e₀
        rw [qbin_succ_succ n k, show n+1-(k+1) = n-k by omega,
            add_mul, e₀, mul_assoc, hdiff, qbin_succ_succ (n-(k+1)) d,
            mul_add, e₁, mul_left_comm (qbin n (k+1)) (X^(d+1)), e₂,
            show k+1+(d+1) = k+1+d+1 by omega,
            qbin_succ_succ n (k+1+d), qbin_succ_succ (k+1+d) k,
            show k+1+d+1 = k+1+(d+1) by omega, pow_add X (k+1) (d+1)]
        ring

/-! ## 7. Gaussian Vandermonde by induction -/

private noncomputable def vterm (a b t i : ℕ) : Polynomial ℤ :=
  (X : Polynomial ℤ) ^ ((a - i) * (t - i)) * qbin a i * qbin b (t - i)

private noncomputable def vsum (a b t : ℕ) : Polynomial ℤ :=
  ∑ i ∈ range (t + 1), vterm a b t i

private theorem vterm_zero (a b t : ℕ) :
    vterm (a + 1) b (t + 1) 0 =
      (X : Polynomial ℤ) ^ (t + 1) * vterm a b (t + 1) 0 := by
  have he : (a + 1) * (t + 1) = (t + 1) + a * (t + 1) := by ring
  simp only [vterm, Nat.sub_zero, qbin_zero_right, mul_one]
  rw [he, pow_add]
  ring

private theorem vterm_step (a b t j : ℕ) (hj : j ≤ t) :
    vterm (a + 1) b (t + 1) (j + 1) =
      vterm a b t j + (X : Polynomial ℤ) ^ (t + 1) * vterm a b (t + 1) (j + 1) := by
  have hsub : (a + 1) - (j + 1) = a - j := by omega
  have htsub : (t + 1) - (j + 1) = t - j := by omega
  have hq : qbin (a + 1) (j + 1) =
      qbin a j + (X : Polynomial ℤ) ^ (j + 1) * qbin a (j + 1) :=
    qbin_succ_succ a j
  by_cases h : j + 1 ≤ a
  · have ha : a - j = (a - (j + 1)) + 1 := by omega
    have ht : t + 1 = (t - j) + (j + 1) := by omega
    have he : (a - j) * (t - j) + (j + 1) =
        (a - (j + 1)) * (t - j) + (t + 1) := by
      rw [ha, ht]
      ring
    have hp : (X : Polynomial ℤ) ^ ((a - j) * (t - j)) *
        (X : Polynomial ℤ) ^ (j + 1) =
        (X : Polynomial ℤ) ^ (t + 1) *
        (X : Polynomial ℤ) ^ ((a - (j + 1)) * (t - j)) := by
      rw [← pow_add, he, pow_add]
      ring
    simp only [vterm, hsub, htsub, hq]
    calc
      (X : Polynomial ℤ) ^ ((a - j) * (t - j)) *
          (qbin a j + (X : Polynomial ℤ) ^ (j + 1) * qbin a (j + 1)) *
          qbin b (t - j) =
          (X : Polynomial ℤ) ^ ((a - j) * (t - j)) * qbin a j * qbin b (t - j) +
          ((X : Polynomial ℤ) ^ ((a - j) * (t - j)) *
            (X : Polynomial ℤ) ^ (j + 1)) * qbin a (j + 1) * qbin b (t - j) := by ring
      _ = _ := by rw [hp]; ring
  · have hz : qbin a (j + 1) = 0 := qbin_eq_zero_of_lt a (j + 1) (by omega)
    simp only [vterm, hsub, htsub, hq, hz]
    ring

private theorem vsum_zero (b t : ℕ) : vsum 0 b t = qbin b t := by
  simp [vsum, Finset.sum_range_succ', vterm]

private theorem vsum_right_zero (a b : ℕ) : vsum a b 0 = 1 := by
  simp [vsum, vterm]

private theorem vsum_succ_succ (a b t : ℕ) :
    vsum (a + 1) b (t + 1) =
      vsum a b t + (X : Polynomial ℤ) ^ (t + 1) * vsum a b (t + 1) := by
  rw [vsum, Finset.sum_range_succ']
  have hs : (∑ j ∈ range (t + 1), vterm (a + 1) b (t + 1) (j + 1)) =
      (∑ j ∈ range (t + 1), vterm a b t j) +
      (X : Polynomial ℤ) ^ (t + 1) *
        (∑ j ∈ range (t + 1), vterm a b (t + 1) (j + 1)) := by
    calc
      _ = ∑ j ∈ range (t + 1),
          (vterm a b t j + (X : Polynomial ℤ) ^ (t + 1) *
            vterm a b (t + 1) (j + 1)) := by
          apply Finset.sum_congr rfl
          intro j hj
          exact vterm_step a b t j (by have := Finset.mem_range.mp hj; omega)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hs, vterm_zero]
  simp only [vsum]
  rw [Finset.sum_range_succ' (fun i => vterm a b (t + 1) i) (t + 1)]
  ring

theorem qbin_vandermonde (a b t : ℕ) :
    qbin (a + b) t =
      ∑ i ∈ range (t + 1), (X : Polynomial ℤ) ^ ((a - i) * (t - i)) *
        qbin a i * qbin b (t - i) := by
  change qbin (a + b) t = vsum a b t
  induction a generalizing t with
  | zero =>
      simpa using (vsum_zero b t).symm
  | succ a ih =>
      cases t with
      | zero => simp [vsum_right_zero]
      | succ t =>
          rw [show a + 1 + b = (a + b) + 1 by omega, qbin_succ_succ]
          rw [ih t, ih (t + 1)]
          exact (vsum_succ_succ a b t).symm

/-! ## 8. Product expansion and the conjecture -/

/-- Vandermonde with the second block of size one. -/
theorem qbin_pascal_right (n t : ℕ) :
    qbin (n+1) (t+1) = qbin n (t+1) + (X : Polynomial ℤ)^(n-t) * qbin n t := by
  rw [qbin_vandermonde, sum_range_succ, sum_range_succ]
  have h : (∑ i ∈ range t, (X : Polynomial ℤ)^((n-i)*(t+1-i)) *
      qbin n i * qbin 1 (t+1-i)) = 0 := by
    refine sum_eq_zero ?_
    intro i hi
    have := mem_range.mp hi
    rw [qbin_eq_zero_of_lt 1 _ (by omega), mul_zero]
  rw [h, show t+1-t = 1 by omega, qbin_self]
  simp [add_comm]

theorem qbin_symm (n t : ℕ) (ht : t ≤ n) : qbin n (n-t) = qbin n t := by
  induction n generalizing t with
  | zero => simp [show t = 0 by omega]
  | succ n ih =>
    cases t with
    | zero => simp [qbin_self]
    | succ t =>
      by_cases h : n = t
      · subst t
        simp [qbin_self]
      rw [show n+1-(t+1) = n-(t+1)+1 by omega, qbin_pascal_right,
          show n-(t+1)+1 = n-t by omega, ih t (by omega),
          show n-(n-(t+1)) = t+1 by omega, ih (t+1) (by omega), qbin_succ_succ]

/-- This version uses a common summation range for the two products of D. -/
theorem qbin_shift (a b k m : ℕ) (hk : k ≤ b) (hm : a ≤ m) :
    qbin (a+b) (b-k) =
      ∑ j ∈ range (m+1), (X : Polynomial ℤ)^(j*(k+j)) * qbin a j * qbin b (k+j) := by
  rw [show b-k = a+b-(a+k) by omega, qbin_symm _ _ (by omega), qbin_vandermonde]
  let f := fun i : ℕ => (X : Polynomial ℤ)^((a-i)*(a+k-i)) * qbin a i * qbin b (a+k-i)
  have htrim : ∑ i ∈ range (a+1), f i = ∑ i ∈ range (a+k+1), f i := by
    refine sum_subset (range_mono (by omega)) ?_
    intro i _ hi
    simp only [mem_range] at hi
    simp [f, qbin_eq_zero_of_lt a i (by omega)]
  change ∑ i ∈ range (a+k+1), f i = _
  rw [← htrim, ← sum_range_reflect f]
  calc
    _ = ∑ j ∈ range (a+1), (X : Polynomial ℤ)^(j*(k+j)) * qbin a j * qbin b (k+j) := by
      refine sum_congr rfl ?_
      intro j hj
      have := mem_range.mp hj
      dsimp [f]
      rw [show a-(a-j) = j by omega,
          show a+k-(a-j) = k+j by omega, qbin_symm a j (by omega)]
    _ = _ := by
      refine sum_subset (range_mono (by omega)) ?_
      intro j _ hj
      simp only [mem_range] at hj
      simp [qbin_eq_zero_of_lt a j (by omega)]

/-- Linearization from Vandermonde on the blocks k and n-k, followed by flag counting. -/
theorem qbin_linear (n k j : ℕ) (hk : k ≤ n) :
    qbin n k * qbin n j =
      ∑ i ∈ range (j+1), (X : Polynomial ℤ)^((k-i)*(j-i)) *
        qbin (k+(j-i)) k * qbin k i * qbin n (k+(j-i)) := by
  have hv := qbin_vandermonde k (n-k) j
  rw [Nat.add_sub_of_le hk] at hv
  rw [hv, mul_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [mul_left_comm (qbin n k), qbin_flag]
  ring

/-- A difference of products with a shared upper index reduces to Pascal minors. -/
theorem qbin_cross (a b k t j : ℕ) (ha : k ≤ a) (hb : k ≤ b) :
    qbin a k * qbin a j * qbin b (t+j) - qbin b k * qbin b j * qbin a (t+j) =
      ∑ i ∈ range (j+1), (X : Polynomial ℤ)^((k-i)*(j-i)) *
        qbin (k+(j-i)) k * qbin k i * PascalMinor a b (k+(j-i)) (t+j) := by
  rw [qbin_linear a k j ha, qbin_linear b k j hb, sum_mul, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i _
  unfold PascalMinor
  ring

/-- Allow the two shifts to be chosen independently. The original D uses t = k. -/
noncomputable def shiftedD (a b k t : ℕ) : Polynomial ℤ :=
  qbin a k * qbin (a+b) (b-t) - qbin b k * qbin (a+b) (a-t)

/-- The expansion is a polynomial identity even when k > t. -/
theorem shiftedD_expansion (a b k t : ℕ) (ha : k ≤ a) (ht : t ≤ a) (hab : a ≤ b) :
    shiftedD a b k t =
      ∑ j ∈ range (b+1), (X : Polynomial ℤ)^(j*(t+j)) *
        ∑ i ∈ range (j+1), (X : Polynomial ℤ)^((k-i)*(j-i)) *
          qbin (k+(j-i)) k * qbin k i * PascalMinor a b (k+(j-i)) (t+j) := by
  have hb := ha.trans hab
  have h := qbin_shift b a t b ht le_rfl
  rw [Nat.add_comm b a] at h
  rw [shiftedD, qbin_shift a b t b (ht.trans hab) hab, h, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro j _
  rw [← qbin_cross a b k t j ha hb]
  ring

theorem nonneg_sum {m : ℕ} {f : ℕ → Polynomial ℤ}
    (h : ∀ i ∈ range m, NonnegCoeffs (f i)) : NonnegCoeffs (∑ i ∈ range m, f i) := by
  induction m with
  | zero => simpa using nonneg_zero
  | succ m ih =>
    rw [sum_range_succ]
    exact (ih (fun i hi => h i (range_mono (Nat.le_succ m) hi))).add
      (h m (mem_range.mpr (Nat.lt_succ_self m)))

theorem shiftedD_nonneg (a b k t : ℕ) (hkt : k ≤ t) (ht : t ≤ a) (hab : a ≤ b) :
    NonnegCoeffs (shiftedD a b k t) := by
  rw [shiftedD_expansion a b k t (hkt.trans ht) ht hab]
  refine nonneg_sum fun j _ => (nonneg_X_pow _).mul ?_
  refine nonneg_sum fun i _ => NonnegCoeffs.mul ?_ ?_
  · exact ((nonneg_X_pow _).mul (qbin_nonneg _ _)).mul (qbin_nonneg _ _)
  · exact pascalMinorNonneg a b _ _ hab (by omega)

/-- Amdeberhan–Callan, Conjecture 15, for the full parameter range. -/
theorem conjecture15 : Conjecture15 := by
  intro a b k ha hab
  exact shiftedD_nonneg a b k k le_rfl ha hab.le

/-! ## 9. The sharp threshold for independent shifts -/

theorem qbin_const (n r : ℕ) (hr : r ≤ n) : (qbin n r).coeff 0 = 1 := by
  induction n generalizing r with
  | zero => simp [show r = 0 by omega]
  | succ n ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [qbin_succ_succ, coeff_add, coeff_X_pow_mul', if_neg (by omega),
          ih r (by omega), add_zero]

/-- Adding rows leaves the low coefficients of a rectangle unchanged. -/
theorem qbin_stable (n m r d : ℕ) (hn : r ≤ n) (hm : n ≤ m) (hd : d ≤ n - r) :
    (qbin m r).coeff d = (qbin n r).coeff d := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [qbin_pascal_right, coeff_add, coeff_X_pow_mul', if_neg (by omega), add_zero]
      exact ih

/-- Enlarging the rectangle by at least one column creates exactly one
partition in the first degree where the two generating functions can differ. -/
theorem qbin_first_jump (a b k : ℕ) (hk : 0 < k) (ha : k ≤ a) (hab : a < b) :
    (qbin b k - qbin a k).coeff (a-k+1) = 1 := by
  cases k with
  | zero => omega
  | succ k =>
    rw [coeff_sub, qbin_stable (a+1) b (k+1) (a-(k+1)+1) (by omega) hab (by omega),
        qbin_pascal_right, coeff_add, coeff_X_pow_mul', if_pos (by omega),
        show a-(k+1)+1-(a-k) = 0 by omega, qbin_const _ _ (by omega)]
    ring

private theorem coeff_first_mul (p q : Polynomial ℤ) (d : ℕ)
    (hp : ∀ i < d, p.coeff i = 0) (hq : q.coeff 0 = 1) :
    (p*q).coeff d = p.coeff d := by
  rw [coeff_mul, sum_eq_single_of_mem (d,0) (mem_antidiagonal.mpr (by simp))]
  · simp [hq]
  · rintro ⟨i,j⟩ h hne
    have hsum : i+j = d := mem_antidiagonal.mp h
    have hi : i < d := by
      by_contra! hle
      exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    change p.coeff i * q.coeff j = 0
    rw [hp i hi, zero_mul]

/-- The obstruction to lowering the shift is always a coefficient of -1. -/
theorem shiftedD_negative (a b k t : ℕ) (ha : k ≤ a) (hab : a < b) (h : t < k) :
    (shiftedD a b k t).coeff (a-k+1) = -1 := by
  have hrect : ∀ d ≤ a-t,
      (qbin (a+b) (b-t) - qbin (a+b) (a-t)).coeff d = 0 := by
    intro d hd
    rw [coeff_sub, qbin_stable (a-t+(b-t)) (a+b) (b-t) d (by omega) (by omega) (by omega),
        qbin_stable (a-t+(b-t)) (a+b) (a-t) d (by omega) (by omega) (by omega),
        ← qbin_symm (a-t+(b-t)) (a-t) (by omega),
        show a-t+(b-t)-(a-t) = b-t by omega, sub_self]
  have hzero : ∀ d < a-k+1, (qbin b k - qbin a k).coeff d = 0 := by
    intro d hd
    rw [coeff_sub, qbin_stable a b k d ha hab.le (by omega), sub_self]
  have decomp : shiftedD a b k t =
      (qbin (a+b) (b-t) - qbin (a+b) (a-t)) * qbin a k -
      (qbin b k - qbin a k) * qbin (a+b) (a-t) := by
    unfold shiftedD
    ring
  rw [decomp, coeff_sub, coeff_first_mul _ _ _ (fun i hi => hrect i (by omega)) (qbin_const a k ha),
      hrect _ (by omega), coeff_first_mul _ _ _ hzero (qbin_const _ _ (by omega)),
      qbin_first_jump a b k (by omega) ha hab]
  ring

/-- Sharp classification for N = a+b, u = b-t and v = a-t. -/
theorem shiftedD_iff (a b k t : ℕ) (ha : k ≤ a) (ht : t ≤ a) (hab : a < b) :
    NonnegCoeffs (shiftedD a b k t) ↔ k ≤ t := by
  constructor
  · intro h
    by_contra! hlt
    have hc := h (a-k+1)
    rw [shiftedD_negative a b k t ha hab hlt] at hc
    omega
  · exact fun h => shiftedD_nonneg a b k t h ht hab.le

end Principia.MathDB.P358005
