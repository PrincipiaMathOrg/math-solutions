import UpperTransform
import Mathlib.Data.Set.Card

namespace WakhareSix
open Polynomial

def interiorRoots (a : ℝ) : Set ℝ := {x | 0 < x ∧ x < 1 ∧ poly a x = 0}

noncomputable def positiveRoots (a : ℝ) : Multiset ℝ :=
  (transformed a).roots.filter (fun y => 0 < y)

theorem positive_card {a : ℝ} (ha : bounds a) : (positiveRoots a).card ≤ 6 := by
  rw [positiveRoots, ← Multiset.countP_eq_card_filter]
  exact positive_root_bound ha

theorem lift_root {a x : ℝ} (ha : bounds a) (hx : x ∈ interiorRoots a) :
    x⁻¹ - 1 ∈ (positiveRoots a).toFinset := by
  obtain ⟨hp,hu,hz⟩ := hx
  have he : (x⁻¹ - 1 + 1) * x = 1 := by rw [sub_add_cancel, inv_mul_cancel₀ hp.ne']
  have hh := homogeneous a x (x⁻¹ - 1) he
  rw [hz, mul_zero] at hh
  rw [Multiset.mem_toFinset, positiveRoots, Multiset.mem_filter, mem_roots (transformed_ne_zero ha)]
  exact ⟨(mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hu.ne')),
    sub_pos.mpr (one_lt_inv₀ hp |>.mpr hu)⟩

theorem lift_injective (a : ℝ) :
    Set.InjOn (fun x : ℝ => x⁻¹ - 1) (interiorRoots a) := by
  intro x _ z _ h
  exact inv_injective (sub_left_inj.mp h)

theorem interior_finite {a : ℝ} (ha : bounds a) : (interiorRoots a).Finite := by
  have hm : Set.MapsTo (fun x : ℝ => x⁻¹ - 1) (interiorRoots a)
      (↑(positiveRoots a).toFinset : Set ℝ) := fun _ hx => lift_root ha hx
  exact Set.Finite.of_injOn hm (lift_injective a) (Finset.finite_toSet _)

theorem count_le_card {a : ℝ} (ha : bounds a) :
    (interiorRoots a).ncard ≤ (positiveRoots a).toFinset.card := by
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard_of_injOn _ (fun _ hx => lift_root ha hx)
    (lift_injective a) (Finset.finite_toSet _)

theorem six_upper {a : ℝ} (ha : bounds a) : (interiorRoots a).ncard ≤ 6 :=
  (count_le_card ha).trans ((positiveRoots a).toFinset_card_le.trans (positive_card ha))

end WakhareSix
