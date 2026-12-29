import LowBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace WakhareSix

def zhom (b u v : ℕ) : ℤ :=
  ∑ j ∈ Finset.range 31,
    zcoeff b j * (u : ℤ) ^ (b * j) * (v : ℤ) ^ (b * (30 - j))

private theorem pow_hom (b j : ℕ) (hj : j < 31) (u v : ℝ) (hv : v ≠ 0) :
    v ^ (b * 30) * (u / v) ^ (b * j) =
      u ^ (b * j) * v ^ (b * (30 - j)) := by
  have hjle : j ≤ 30 := Nat.le_of_lt_succ hj
  have he : b * 30 = b * j + b * (30 - j) := by
    calc
      b * 30 = b * (j + (30 - j)) := by rw [Nat.add_sub_of_le hjle]
      _ = b * j + b * (30 - j) := by rw [mul_add]
  rw [he, pow_add, div_pow]
  have hvpow : v ^ (b * j) ≠ 0 := pow_ne_zero _ hv
  field_simp

theorem h_hom (b u v : ℕ) (hv : 0 < v) :
    (v : ℝ) ^ (b * 30) * (scale : ℝ) * h b ((u : ℝ) / (v : ℝ)) =
      (zhom b u v : ℝ) := by
  have hv0 : (v : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hv)
  unfold h zhom
  rw [Int.cast_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjlt : j < 31 := Finset.mem_range.mp hj
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  calc
    (v : ℝ) ^ (b * 30) * (scale : ℝ) *
        (hCoe b j * ((u : ℝ) / (v : ℝ)) ^ (b * j)) =
      (zcoeff b j : ℝ) *
        ((v : ℝ) ^ (b * 30) * ((u : ℝ) / (v : ℝ)) ^ (b * j)) := by
        rw [scaled_coeff b j hjlt]
        ring
    _ = (zcoeff b j : ℝ) * (u : ℝ) ^ (b * j) *
          (v : ℝ) ^ (b * (30 - j)) := by
        rw [pow_hom b j hjlt _ _ hv0]
        ring

def F (u v : ℕ) : ℤ :=
  (v : ℤ) * ((v : ℤ) ^ 30 - (u : ℤ) ^ 30) ^ 31 * zhom 31 u v

def G (u v : ℕ) : ℤ :=
  ((v : ℤ) ^ 31 - (u : ℤ) ^ 31) ^ 31 * zhom 30 u v

theorem scaled_poly_hom (a : ℝ) (u v : ℕ) (hv : 0 < v) :
    (scale : ℝ) * (v : ℝ) ^ 1861 * poly a ((u : ℝ) / (v : ℝ)) =
      31 * a * (F u v : ℝ) - 30 * (G u v : ℝ) := by
  have hv0 : (v : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hv)
  let x : ℝ := (u : ℝ) / (v : ℝ)
  have h31 := h_hom 31 u v hv
  have h30 := h_hom 30 u v hv
  change (v : ℝ) ^ (31 * 30) * (scale : ℝ) * h 31 x = (zhom 31 u v : ℝ) at h31
  change (v : ℝ) ^ (30 * 30) * (scale : ℝ) * h 30 x = (zhom 30 u v : ℝ) at h30
  have d30 : (1 - x ^ 30) * (v : ℝ) ^ 30 =
      (v : ℝ) ^ 30 - (u : ℝ) ^ 30 := by
    dsimp [x]
    rw [div_pow]
    field_simp
  have d31 : (1 - x ^ 31) * (v : ℝ) ^ 31 =
      (v : ℝ) ^ 31 - (u : ℝ) ^ 31 := by
    dsimp [x]
    rw [div_pow]
    field_simp
  have e30 : (1 - x ^ 30) ^ 31 * (v : ℝ) ^ 930 =
      ((v : ℝ) ^ 30 - (u : ℝ) ^ 30) ^ 31 := by
    calc
      (1 - x ^ 30) ^ 31 * (v : ℝ) ^ 930 =
          ((1 - x ^ 30) * (v : ℝ) ^ 30) ^ 31 := by ring
      _ = _ := by rw [d30]
  have e31 : (1 - x ^ 31) ^ 31 * (v : ℝ) ^ 961 =
      ((v : ℝ) ^ 31 - (u : ℝ) ^ 31) ^ 31 := by
    calc
      (1 - x ^ 31) ^ 31 * (v : ℝ) ^ 961 =
          ((1 - x ^ 31) * (v : ℝ) ^ 31) ^ 31 := by ring
      _ = _ := by rw [d31]
  have first : (scale : ℝ) * (v : ℝ) ^ 1861 *
      ((1 - x ^ 30) ^ 31 * h 31 x) =
      (v : ℝ) * ((v : ℝ) ^ 30 - (u : ℝ) ^ 30) ^ 31 *
        (zhom 31 u v : ℝ) := by
    calc
      _ = (v : ℝ) * ((1 - x ^ 30) ^ 31 * (v : ℝ) ^ 930) *
          ((v : ℝ) ^ (31 * 30) * (scale : ℝ) * h 31 x) := by ring
      _ = _ := by rw [e30, h31]
  have second : (scale : ℝ) * (v : ℝ) ^ 1861 *
      ((1 - x ^ 31) ^ 31 * h 30 x) =
      ((v : ℝ) ^ 31 - (u : ℝ) ^ 31) ^ 31 *
        (zhom 30 u v : ℝ) := by
    calc
      _ = ((1 - x ^ 31) ^ 31 * (v : ℝ) ^ 961) *
          ((v : ℝ) ^ (30 * 30) * (scale : ℝ) * h 30 x) := by ring
      _ = _ := by rw [e31, h30]
  change (scale : ℝ) * (v : ℝ) ^ 1861 * poly a x = _
  simp only [poly, F, G, Int.cast_mul, Int.cast_sub, Int.cast_pow,
    Int.cast_natCast]
  calc
    _ = 31 * a * ((scale : ℝ) * (v : ℝ) ^ 1861 *
          ((1 - x ^ 30) ^ 31 * h 31 x)) -
        30 * ((scale : ℝ) * (v : ℝ) ^ 1861 *
          ((1 - x ^ 31) ^ 31 * h 30 x)) := by ring
    _ = _ := by rw [first, second]

end WakhareSix
