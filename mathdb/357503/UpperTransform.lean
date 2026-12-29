import UpperSigns
import Mathlib.Algebra.Ring.GeomSum

/-! The positive roots in the new variable y correspond to x = 1/(1+y). -/
namespace WakhareSix
open Polynomial

noncomputable def geom (d : ℕ) (v : ℝ) : ℝ := ∑ j ∈ Finset.range d, v ^ j

theorem part_diff (b j : ℕ) :
    (part b true j : ℝ) - (part b false j : ℝ) = (zcoeff b j : ℝ) := by
  have he := congrArg (fun n : ℤ => (n : ℝ)) (Int.toNat_sub_toNat_neg (zcoeff b j))
  simp only [Int.cast_sub, Int.cast_natCast] at he
  exact he

theorem eval_aux (a d b e n : ℕ) (f : ℕ → ℕ) (y : ℝ) :
    eval₂ (Nat.castRingHom ℝ) y (((X + 1) ^ a) *
      (∑ j ∈ Finset.range d, (X + 1) ^ j) ^ e *
      ∑ j ∈ Finset.range n, C (f j) * (X + 1) ^ (b * (30 - j))) =
    (y + 1) ^ a * (geom d (y + 1)) ^ e *
      ∑ j ∈ Finset.range n, (f j : ℝ) * (y + 1) ^ (b * (30 - j)) := by
  have hc (m : ℕ) : Nat.castRingHom ℝ m = (m : ℝ) := rfl
  simp only [geom, eval₂_mul, eval₂_pow, eval₂_C, eval₂_add, eval₂_X, eval₂_one, hc,
    eval₂_finsetSum]

theorem eval_form_real (b : ℕ) (pos : Bool) (y : ℝ) :
    ((form b pos).map (Nat.castRingHom ℝ)).eval y =
      (y + 1) ^ (b - 30) * (geom (61 - b) (y + 1)) ^ 31 *
        ∑ j ∈ Finset.range 31, (part b pos j : ℝ) * (y + 1) ^ (b * (30 - j)) := by
  rw [eval_map]
  exact eval_aux (b - 30) (61 - b) b 31 31 (part b pos) y

theorem reverse_power (x v : ℝ) (hx : v * x = 1) (b j : ℕ) (hj : j < 31) :
    v ^ (b * (30 - j)) = v ^ (b * 30) * x ^ (b * j) := by
  have he : b * 30 = b * (30 - j) + b * j := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (show j ≤ 30 by omega)]
  rw [he, pow_add, mul_assoc, ← mul_pow, hx, one_pow, mul_one]

theorem eval_signed (b : ℕ) (x y : ℝ) (hx : (y + 1) * x = 1) :
    (signedForm b).eval y = (y + 1) ^ (b - 30) * (geom (61 - b) (y + 1)) ^ 31 *
      ((scale : ℝ) * (y + 1) ^ (b * 30) * h b x) := by
  rw [signedForm, eval_sub, eval_form_real, eval_form_real, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' := Finset.mem_range.mp hj
  rw [← sub_mul, part_diff, scaled_coeff b j hj', reverse_power x (y + 1) hx b j hj']
  ring

theorem geom_factor (v x : ℝ) (hx : v * x = 1) (n : ℕ) :
    (1 - x) * geom (n + 1) v = v ^ n * (1 - x ^ (n + 1)) := by
  have hv : v ≠ 0 := left_ne_zero_of_mul_eq_one hx
  apply mul_left_cancel₀ hv
  rw [← mul_assoc, mul_sub, mul_one, hx, geom, mul_geom_sum, ← mul_assoc, ← pow_succ',
    mul_sub, mul_one, ← mul_pow, hx, one_pow]

theorem rearrange (v w u d z : ℝ) (hg : w * u = v ^ 29 * d) :
    w ^ 31 * (v ^ (31 - 30 : ℕ) * u ^ 31 * (z * v ^ (31 * 30 : ℕ))) =
      z * v ^ 1830 * d ^ 31 := by
  calc
    _ = v * (w * u) ^ 31 * (z * v ^ 930) := by rw [mul_pow]; ring
    _ = _ := by rw [hg, mul_pow]; ring

theorem rearrange' (v w u d z : ℝ) (hg : w * u = v ^ 30 * d) :
    w ^ 31 * (v ^ (30 - 30 : ℕ) * u ^ 31 * (z * v ^ (30 * 30 : ℕ))) =
      z * v ^ 1830 * d ^ 31 := by
  calc
    _ = (w * u) ^ 31 * (z * v ^ 900) := by rw [mul_pow]; ring
    _ = _ := by rw [hg, mul_pow]; ring

theorem homogeneous (a x y : ℝ) (hx : (y + 1) * x = 1) :
    (1 - x) ^ 31 * (transformed a).eval y = (scale : ℝ) * (y + 1) ^ 1830 * poly a x := by
  have hk := rearrange (y + 1) (1 - x) (geom 30 (y + 1)) (1 - x ^ 30)
    (scale : ℝ) (geom_factor _ _ hx 29)
  have hr := rearrange' (y + 1) (1 - x) (geom 31 (y + 1)) (1 - x ^ 31)
    (scale : ℝ) (geom_factor _ _ hx 30)
  rw [transformed, eval_sub, eval_mul, eval_mul, eval_C, eval_C,
    eval_signed 31 x y hx, eval_signed 30 x y hx, poly]
  generalize y + 1 = v at *
  generalize 1 - x = w at *
  generalize 1 - x ^ 30 = d at *
  generalize 1 - x ^ 31 = e at *
  rw [mul_sub, mul_sub, mul_left_comm (w ^ 31) (31 * a), mul_left_comm (w ^ 31) 30,
    ← mul_assoc _ _ (h 31 x), ← mul_assoc _ _ (h 30 x),
    ← mul_assoc (w ^ 31) _ (h 31 x), ← mul_assoc (w ^ 31) _ (h 30 x), hk, hr]
  ring

end WakhareSix
