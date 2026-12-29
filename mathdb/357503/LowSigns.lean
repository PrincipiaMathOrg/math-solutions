import LowEval
import Mathlib.Tactic.Linarith

namespace WakhareSix

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 2048 in
theorem F_zero_pos : (0 : ℤ) < F 0 1 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 2048 in
theorem sign_zero_int : 30 * 100000 * G 0 1 < 31 * 97752 * F 0 1 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 2048 in
theorem check_one_third : (0 : ℤ) < F 1 3 ∧
    31 * 97753 * F 1 3 < 30 * 100000 * G 1 3 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 2048 in
theorem check_half : (0 : ℤ) < F 1 2 ∧
    30 * 100000 * G 1 2 < 31 * 97752 * F 1 2 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 2048 in
theorem check_two_thirds : (0 : ℤ) < F 2 3 ∧
    31 * 97753 * F 2 3 < 30 * 100000 * G 2 3 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 2048 in
theorem check_five_sevenths : (0 : ℤ) < F 5 7 ∧
    30 * 100000 * G 5 7 < 31 * 97752 * F 5 7 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 2048 in
theorem check_twenty_twentysevenths : (0 : ℤ) < F 20 27 ∧
    31 * 97753 * F 20 27 < 30 * 100000 * G 20 27 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 2048 in
theorem check_three_fourths : (0 : ℤ) < F 3 4 ∧
    30 * 100000 * G 3 4 < 31 * 97752 * F 3 4 := by decide

theorem positive_from_int (a : ℝ) (u v : ℕ) (hv : 0 < v)
    (ha : 97752 < 100000 * a) (hf : (0 : ℤ) < F u v)
    (hc : 30 * 100000 * G u v < 31 * 97752 * F u v) :
    0 < poly a ((u : ℝ) / (v : ℝ)) := by
  have hfac : 0 < (scale : ℝ) * (v : ℝ) ^ 1861 := by
    have hs : (0 : ℝ) < scale := by
      exact_mod_cast (Nat.factorial_pos 31)
    have hv' : (0 : ℝ) < v := by exact_mod_cast hv
    exact mul_pos hs (pow_pos hv' _)
  have hf' : (0 : ℝ) < (F u v : ℝ) := by exact_mod_cast hf
  have hc' : 30 * 100000 * (G u v : ℝ) <
      31 * 97752 * (F u v : ℝ) := by exact_mod_cast hc
  have hm := mul_lt_mul_of_pos_right ha hf'
  have hlin : 0 < 31 * a * (F u v : ℝ) - 30 * (G u v : ℝ) := by
    nlinarith
  have hp := scaled_poly_hom a u v hv
  by_contra hn
  have hnon : poly a ((u : ℝ) / (v : ℝ)) ≤ 0 := le_of_not_gt hn
  have hprod : (scale : ℝ) * (v : ℝ) ^ 1861 *
      poly a ((u : ℝ) / (v : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt hfac) hnon
  linarith

theorem negative_from_int (a : ℝ) (u v : ℕ) (hv : 0 < v)
    (ha : 100000 * a < 97753) (hf : (0 : ℤ) < F u v)
    (hc : 31 * 97753 * F u v < 30 * 100000 * G u v) :
    poly a ((u : ℝ) / (v : ℝ)) < 0 := by
  have hfac : 0 < (scale : ℝ) * (v : ℝ) ^ 1861 := by
    have hs : (0 : ℝ) < scale := by
      exact_mod_cast (Nat.factorial_pos 31)
    have hv' : (0 : ℝ) < v := by exact_mod_cast hv
    exact mul_pos hs (pow_pos hv' _)
  have hf' : (0 : ℝ) < (F u v : ℝ) := by exact_mod_cast hf
  have hc' : 31 * 97753 * (F u v : ℝ) <
      30 * 100000 * (G u v : ℝ) := by exact_mod_cast hc
  have hm := mul_lt_mul_of_pos_right ha hf'
  have hlin : 31 * a * (F u v : ℝ) - 30 * (G u v : ℝ) < 0 := by
    nlinarith
  have hp := scaled_poly_hom a u v hv
  by_contra hn
  have hnon : 0 ≤ poly a ((u : ℝ) / (v : ℝ)) := le_of_not_gt hn
  have hprod : 0 ≤ (scale : ℝ) * (v : ℝ) ^ 1861 *
      poly a ((u : ℝ) / (v : ℝ)) :=
    mul_nonneg (le_of_lt hfac) hnon
  linarith

theorem seven_signs (a : ℝ) (ha : 0 < a)
    (heq : a ^ 30 * (1 + a) = 1) :
    0 < poly a 0 ∧ poly a (1 / 3) < 0 ∧
    0 < poly a (1 / 2) ∧ poly a (2 / 3) < 0 ∧
    0 < poly a (5 / 7) ∧ poly a (20 / 27) < 0 ∧
    0 < poly a (3 / 4) := by
  obtain ⟨hal, hau⟩ := alpha_bounds_aux a ha heq
  constructor
  · simpa using positive_from_int a 0 1 (by decide) hal F_zero_pos sign_zero_int
  constructor
  · simpa using negative_from_int a 1 3 (by decide) hau
      check_one_third.1 check_one_third.2
  constructor
  · simpa using positive_from_int a 1 2 (by decide) hal
      check_half.1 check_half.2
  constructor
  · simpa using negative_from_int a 2 3 (by decide) hau
      check_two_thirds.1 check_two_thirds.2
  constructor
  · simpa using positive_from_int a 5 7 (by decide) hal
      check_five_sevenths.1 check_five_sevenths.2
  constructor
  · simpa using negative_from_int a 20 27 (by decide) hau
      check_twenty_twentysevenths.1 check_twenty_twentysevenths.2
  · simpa using positive_from_int a 3 4 (by decide) hal
      check_three_fourths.1 check_three_fourths.2

end WakhareSix
