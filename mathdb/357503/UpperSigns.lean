import UpperCheck
import Mathlib.Tactic.Linarith

namespace WakhareSix
open Polynomial

noncomputable def signedForm (b : ℕ) : ℝ[X] :=
  (form b true).map (Nat.castRingHom ℝ) - (form b false).map (Nat.castRingHom ℝ)

noncomputable def transformed (a : ℝ) : ℝ[X] :=
  C (31 * a) * signedForm 31 - C 30 * signedForm 30

def bounds (a : ℝ) : Prop := 97752 < 100000 * a ∧ 100000 * a < 97753

theorem sign_of_passes {a : ℝ} (ha : bounds a) (i fp fm gp gm : ℕ)
    (hc : passes i fp fm gp gm = true) :
    SignType.sign (31 * a * ((fp : ℝ) - fm) - 30 * ((gp : ℝ) - gm)) = wantedSign i := by
  have hp : 0 ≤ (fp : ℝ) := Nat.cast_nonneg fp
  have hm : 0 ≤ (fm : ℝ) := Nat.cast_nonneg fm
  unfold passes at hc
  unfold wantedSign
  by_cases hi : plusAt i = true
  · rw [if_pos hi, decide_eq_true_eq] at hc
    rw [if_pos hi, sign_eq_one_iff]
    have hr : 31 * 97753 * (fm : ℝ) + 30 * 100000 * (gp : ℝ) <
        31 * 97752 * (fp : ℝ) + 30 * 100000 * (gm : ℝ) := by exact_mod_cast hc
    linarith only [hr, mul_le_mul_of_nonneg_right ha.1.le hp,
      mul_le_mul_of_nonneg_right ha.2.le hm]
  · rw [if_neg hi, decide_eq_true_eq] at hc
    rw [if_neg hi, sign_eq_neg_one_iff]
    have hr : 31 * 97753 * (fp : ℝ) + 30 * 100000 * (gm : ℝ) <
        31 * 97752 * (fm : ℝ) + 30 * 100000 * (gp : ℝ) := by exact_mod_cast hc
    linarith only [hr, mul_le_mul_of_nonneg_right ha.1.le hm,
      mul_le_mul_of_nonneg_right ha.2.le hp]

theorem signed_coeff (b i : ℕ) :
    (signedForm b).coeff i = ((form b true).coeff i : ℝ) - (form b false).coeff i := by
  rw [signedForm, coeff_sub, coeff_map, coeff_map]
  rfl

theorem transformed_coeff (a : ℝ) (i : ℕ) :
    (transformed a).coeff i = 31 * a * (signedForm 31).coeff i - 30 * (signedForm 30).coeff i := by
  rw [transformed, coeff_sub, coeff_C_mul, coeff_C_mul]

theorem coeff_sign {a : ℝ} (ha : bounds a) (i : ℕ) (hi : i < 1831) :
    SignType.sign ((transformed a).coeff i) = wantedSign i := by
  rw [transformed_coeff, signed_coeff, signed_coeff]
  exact sign_of_passes ha i _ _ _ _ (passes_coeff i hi)

theorem top_positive {a : ℝ} (ha : bounds a) : 0 < (transformed a).coeff 1830 := by
  have h := coeff_sign ha 1830 (by decide)
  rw [show wantedSign 1830 = 1 from by decide, sign_eq_one_iff] at h
  exact h

theorem transformed_ne_zero {a : ℝ} (ha : bounds a) : transformed a ≠ 0 := by
  intro h
  have hc := top_positive ha
  rw [h, coeff_zero] at hc
  exact lt_irrefl _ hc

theorem signed_above {b i : ℕ} (hp : fits b true) (hm : fits b false) (hi : 1830 < i) :
    (signedForm b).coeff i = 0 := by
  rw [signed_coeff, coeff_eq_zero_of_natDegree_lt ((degree_form hp).trans_lt hi),
    coeff_eq_zero_of_natDegree_lt ((degree_form hm).trans_lt hi), sub_self]

theorem transformed_degree {a : ℝ} (ha : bounds a) : (transformed a).natDegree = 1830 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (top_positive ha).ne'
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  obtain ⟨h₁,h₂,h₃,h₄⟩ := fits_all
  rw [transformed_coeff, signed_above h₁ h₂ hi, signed_above h₃ h₄ hi, mul_zero, mul_zero,
    sub_self]

theorem transformed_signs {a : ℝ} (ha : bounds a) :
    (transformed a).coeffList.map SignType.sign = (List.range 1831).reverse.map wantedSign := by
  rw [coeffList, withBotSucc_degree_eq_natDegree_add_one (transformed_ne_zero ha),
    transformed_degree ha, List.map_map]
  apply List.map_congr_left
  intro i hi
  exact coeff_sign ha i (List.mem_range.mp (List.mem_reverse.mp hi))

theorem six_variations {a : ℝ} (ha : bounds a) : (transformed a).signVariations = 6 := by
  unfold signVariations
  rw [transformed_signs ha]
  exact changes

theorem positive_root_bound {a : ℝ} (ha : bounds a) :
    (transformed a).roots.countP (fun y => 0 < y) ≤ 6 := by
  rw [← six_variations ha]
  exact roots_countP_pos_le_signVariations _

end WakhareSix
