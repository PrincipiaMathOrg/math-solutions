import SixUpper
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.FunProp

/-! Equality in the Descartes bound implies simplicity in the original variable. -/
namespace WakhareSix

open Polynomial Filter Topology

theorem positive_nodup {a : ℝ} (ha : bounds a) (hs : 6 ≤ (interiorRoots a).ncard) :
    (positiveRoots a).Nodup := by
  rw [← Multiset.toFinset_card_eq_card_iff_nodup]
  exact le_antisymm (positiveRoots a).toFinset_card_le
    ((positive_card ha).trans (hs.trans (count_le_card ha)))

theorem simple_transformed {a y : ℝ} (ha : bounds a) (hs : 6 ≤ (interiorRoots a).ncard)
    (hy : 0 < y) (he : (transformed a).eval y = 0) :
    (transformed a).derivative.eval y ≠ 0 := by
  have hn := Multiset.nodup_iff_count_le_one.mp (positive_nodup ha hs) y
  rw [positiveRoots, Multiset.count_filter_of_pos hy, count_roots] at hn
  exact fun h => hn.not_gt ((one_lt_rootMultiplicity_iff_isRoot
    (transformed_ne_zero ha)).mpr ⟨he,h⟩)

theorem poly_diff (a x : ℝ) : DifferentiableAt ℝ (poly a) x := by
  unfold poly h
  fun_prop

theorem simple_original {a x : ℝ} (ha : bounds a) (hs : 6 ≤ (interiorRoots a).ncard)
    (hx : x ∈ interiorRoots a) : deriv (poly a) x ≠ 0 := by
  have hm := lift_root ha hx
  rw [Multiset.mem_toFinset, positiveRoots, Multiset.mem_filter, mem_roots
    (transformed_ne_zero ha)] at hm
  have hy : (transformed a).eval (x⁻¹ - 1) = 0 := hm.1
  have hdy := simple_transformed ha hs hm.2 hy
  have hn : x ≠ 0 := hx.1.ne'
  have hu : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.1.ne'
  have hz : poly a x = 0 := hx.2.2
  have hw : DifferentiableAt ℝ (fun u : ℝ => (1 - u) ^ 31) x := by fun_prop
  have hv : DifferentiableAt ℝ (fun u : ℝ => (scale : ℝ) * (u⁻¹ - 1 + 1) ^ 1830) x := by
    fun_prop (disch := exact hn)
  have hl := hw.hasDerivAt.mul (((transformed a).hasDerivAt (x⁻¹ - 1)).comp x
    ((hasDerivAt_inv hn).sub_const 1))
  have hr := hv.hasDerivAt.mul (poly_diff a x).hasDerivAt
  have he := hl.unique (hr.congr_of_eventuallyEq (by
    filter_upwards [eventually_ne_nhds hn] with u hu'
    exact homogeneous a u (u⁻¹ - 1) (by rw [sub_add_cancel, inv_mul_cancel₀ hu'])))
  intro hd
  simp only [Function.comp_apply, hy, hz, hd, mul_zero, zero_add] at he
  exact (mul_ne_zero (pow_ne_zero 31 hu)
    (mul_ne_zero hdy (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hn))))) he

end WakhareSix
