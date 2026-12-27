import Problem357173Pair
import Mathlib.Data.Nat.Factorization.Root
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Endpoint counts and reduction to the complete residue formula

These lemmas use no number field theory. Here d is the divisibility square
root. The final file supplies the class-number evaluation of the residues.
-/
namespace Principia.MathDB.Problem357173

open Finset

/-- Count all positive multiples of the divisibility ceiling root within
a rational part of the full interval, with inclusion of the boundary. -/
theorem endpoint_count (p n b : ℕ) (hp : 0 < p) (hb : 0 < b)
    (hc : ∀ j : ℕ, j < n ↔ b*j ≤ p)
    (hm : Nat.floorRoot 2 p * Nat.ceilRoot 2 p = p) :
    squareEndpoints p n = Nat.floorRoot 2 p / b := by
  let d := Nat.floorRoot 2 p
  let u := Nat.ceilRoot 2 p
  have hu : 0 < u := Nat.pos_of_ne_zero (Nat.ceilRoot_ne_zero.mpr ⟨by decide, hp.ne'⟩)
  have hd : d*u = p := hm
  have lim (k : ℕ) : k ≤ d/b ↔ k*u < n := by
    rw [hc, Nat.le_div_iff_mul_le hb, mul_comm k b, ← mul_assoc, ← hd,
      Nat.mul_le_mul_right_iff hu]
  have freq (j : ℕ) : p ∣ j^2 ↔ u ∣ j :=
    Nat.dvd_pow_iff_ceilRoot_dvd (by decide : (2 : ℕ) ≠ 0)
  have he : squareEndpoints p n = #{j ∈ range n | 0 < j ∧ p ∣ j^2} := by
    unfold squareEndpoints
    rw [← sum_filter]
    simp
  have hI : #(Icc 1 (d/b)) = d/b := by simp
  rw [he]
  change _ = d/b
  conv_rhs => rw [← hI]
  symm
  refine card_bij (fun k _ => k*u) ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_range.mpr ((lim k).mp hk₂),
      Nat.mul_pos hk₁ hu, (freq _).mpr (dvd_mul_left u k)⟩
  · intro k _ l _ e
    exact Nat.eq_of_mul_eq_mul_right hu e
  · intro j hj
    obtain ⟨hr,hj₀,hdiv⟩ := mem_filter.mp hj
    obtain ⟨k, hk⟩ := (freq j).mp hdiv
    rw [mul_comm] at hk
    have hk₀ : 0 < k := Nat.pos_of_ne_zero (by
      intro e
      rw [e, zero_mul] at hk
      omega)
    refine ⟨k, mem_Icc.mpr ⟨hk₀, (lim k).mpr ?_⟩, hk.symm⟩
    rw [← hk]
    exact mem_range.mp hr

private lemma square_parity (p : ℕ) :
    2 ∣ Nat.floorRoot 2 p ↔ 4 ∣ p := by
  rw [← Nat.pow_dvd_iff_dvd_floorRoot]
  norm_num

/-- The residue of the square part that occurs in Garcia's correction. -/
def epsilon (p : ℕ) : ℕ := if Nat.floorRoot 2 p % 4 = 3 then 1 else 0

theorem odd_endpoints (p n : ℕ) (hp : p+1 = 4*n)
    (hm : Nat.floorRoot 2 p * Nat.ceilRoot 2 p = p) :
    Nat.floorRoot 2 p = 4*squareEndpoints p n + 1 + 2*epsilon p := by
  rw [endpoint_count p n 4 (by omega) (by decide) (by intro j; omega) hm]
  have h := square_parity p
  unfold epsilon
  split <;> omega

theorem half_endpoints (p : ℕ) (hp : 0 < p)
    (hm : Nat.floorRoot 2 p * Nat.ceilRoot 2 p = p) :
    Nat.floorRoot 2 p = 2*squareEndpoints p (p/2+1) + (if p%4 = 0 then 0 else 1) := by
  rw [endpoint_count p (p/2+1) 2 hp (by decide) (by intro j; omega) hm]
  have h := square_parity p
  split <;> omega

/-- An elementary proof by divisibility. A factorization p = d²a gives
p ∣ (da)². Conversely p = uv and p ∣ u² imply v ∣ u and hence v² ∣ p. -/
theorem root_product (p : ℕ) (hp : 0 < p) :
    Nat.floorRoot 2 p * Nat.ceilRoot 2 p = p := by
  let d := Nat.floorRoot 2 p
  let u := Nat.ceilRoot 2 p
  have test (t : ℕ) : p ∣ t^2 ↔ u ∣ t :=
    Nat.dvd_pow_iff_ceilRoot_dvd (by decide : (2 : ℕ) ≠ 0)
  apply dvd_antisymm
  · obtain ⟨a,ha⟩ := (Nat.floorRoot_pow_dvd : d^2 ∣ p)
    have hv : u ∣ d*a := (test _).mp ⟨a, by rw [ha]; ring⟩
    have e : p = d*(d*a) := by rw [ha]; ring
    calc
      d*u ∣ d*(d*a) := mul_dvd_mul_left d hv
      _ = p := e.symm
  · have hu : u ∣ p := (test p).mp (by simp [pow_two])
    obtain ⟨v,hv⟩ := hu
    obtain ⟨c,hc⟩ := (test u).mpr dvd_rfl
    have hpos : 0 < u := Nat.pos_of_ne_zero (Nat.ceilRoot_ne_zero.mpr ⟨by decide, hp.ne'⟩)
    have he : u = v*c := by
      apply Nat.eq_of_mul_eq_mul_left hpos
      rw [← pow_two, hc, hv, mul_assoc]
    have hdiv : v ∣ d := Nat.pow_dvd_iff_dvd_floorRoot.mp
      (show v^2 ∣ p from ⟨c, by rw [hv, he]; ring⟩)
    calc
      p = v*u := hv.trans (mul_comm u v)
      _ ∣ Nat.floorRoot 2 p * Nat.ceilRoot 2 p := mul_dvd_mul_right hdiv u

/-- In this reduction H is normalized as a sum of h/w, i.e., half the sum
of the usual weighted class numbers. The equation for the residue sum is
the sole external input. -/
theorem paired_reduction (n p M : ℕ) (H : ℝ) (hn : 4 ≤ n) (hp : p+1 = 4*n)
    (hM : M = n^2/p)
    (hres : (squareResidues p : ℝ) = p*((p : ℝ) - Nat.floorRoot 2 p)/2 - 2*p*H) :
    ((M : ℝ)*p+2*n)/3 - (firstFloors p M + (secondFloors p M : ℝ)) =
      ((n%4 : ℕ) : ℝ)*((n : ℝ)-1)/6 + (1+(epsilon p : ℝ))/2 + H := by
  have hp₀ : 0 < p := by omega
  have he := congrArg (Nat.cast : ℕ → ℝ) (odd_endpoints p n hp (root_product p hp₀))
  have h := congrArg (Nat.cast : ℕ → ℝ) (paired_error n p M hn hp hM)
  rw [Nat.cast_add, Nat.cast_add] at h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show 1 ≤ n by omega),
    Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one, Nat.cast_ofNat] at h he
  apply mul_left_cancel₀ (show 12*(p : ℝ) ≠ 0 by positivity)
  linear_combination -h - 6*hres + 3*(p : ℝ)*he

private lemma cast_division (p b : ℕ) (hb : 0 < b) :
    ((p/b : ℕ) : ℝ) = ((p : ℝ) - ↑(p%b)) / b := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.mod_add_div p b)
  rw [Nat.cast_add, Nat.cast_mul] at h
  rw [eq_div_iff (by positivity)]
  linarith

/-- An exact formula at every positive modulus, in the centering used by
Chamberland and Dilcher. H is the sum of the class-to-unit ratios. -/
theorem quarter_reduction (p : ℕ) (H : ℝ) (hp : 0 < p)
    (hres : (squareResidues p : ℝ) = p*((p : ℝ) - Nat.floorRoot 2 p)/2 - 2*p*H) :
    (firstFloors p (p/4) : ℝ) - ((p : ℝ)^2-1)/12 =
      ((p : ℝ)-1)*(1-((p%4 : ℕ) : ℝ))/8 + ((Nat.floorRoot 2 p : ℝ)-1)/4
        - (if p%2 = 0 then 1/8 else 0) + (if p%4 = 0 then 1/2 else 0) - H := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (quarter_residues p _ _ hp rfl rfl)
  have he := congrArg (Nat.cast : ℕ → ℝ) (half_endpoints p hp (root_product p hp))
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, apply_ite
    (Nat.cast : ℕ → ℝ), Nat.cast_zero] at h he
  rw [cast_division p 2 (by decide), cast_division p 4 (by decide)] at h

  have hc : p%4 = 0 ∧ p%2 = 0 ∨ p%4 = 1 ∧ p%2 = 1 ∨
      p%4 = 2 ∧ p%2 = 0 ∨ p%4 = 3 ∧ p%2 = 1 := by omega
  rcases hc with ⟨h₄,h₂⟩|⟨h₄,h₂⟩|⟨h₄,h₂⟩|⟨h₄,h₂⟩ <;>
    norm_num [h₄,h₂] at h he ⊢ <;>
    apply mul_left_cancel₀ (show 6*(p : ℝ) ≠ 0 by positivity) <;>
    linear_combination h + 3*hres - 3*(p : ℝ)*he

end Principia.MathDB.Problem357173
