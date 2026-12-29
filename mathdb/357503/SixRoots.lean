import SixLower
import SixCount

/-!
Wakhare, Conjecture 2, k = 31, r = 30.

There are exactly six roots in the open unit interval, all simple. The
coefficient sum is the one in (1.3), and poly is exactly (1.4). The positive
parameter is characterized by a^30 (1+a) = 1.
-/
namespace WakhareSix

theorem six_distinct (a : ℝ) (ha : 0 < a) (heq : a ^ 30 * (1 + a) = 1) :
    (interiorRoots a).ncard = 6 := by
  have hb : bounds a := alpha_bounds a ha heq
  obtain ⟨x₁,x₂,x₃,x₄,x₅,x₆,h₀,h₁,h₂,h₃,h₄,h₅,h₆,z₁,z₂,z₃,z₄,z₅,z₆⟩ :=
    six_lower a ha heq
  exact le_antisymm (six_upper hb)
    (ordered_lower hb h₀ h₁ h₂ h₃ h₄ h₅ h₆ z₁ z₂ z₃ z₄ z₅ z₆)

theorem exactly_six_simple_roots (a : ℝ) (ha : 0 < a) (heq : a ^ 30 * (1 + a) = 1) :
    {x : ℝ | 0 < x ∧ x < 1 ∧ poly a x = 0}.ncard = 6 ∧
      ∀ x : ℝ, 0 < x → x < 1 → poly a x = 0 → deriv (poly a) x ≠ 0 := by
  have hc := six_distinct a ha heq
  refine ⟨hc, fun _ hp hu hz => ?_⟩
  exact simple_original (alpha_bounds a ha heq) hc.ge ⟨hp,hu,hz⟩

theorem wakhare_31_30 :
    ∃! a : ℝ, 0 < a ∧ a ^ 30 * (1 + a) = 1 ∧
      {x : ℝ | 0 < x ∧ x < 1 ∧ poly a x = 0}.ncard = 6 ∧
      ∀ x : ℝ, 0 < x → x < 1 → poly a x = 0 → deriv (poly a) x ≠ 0 := by
  obtain ⟨a,⟨ha,heq⟩,hu⟩ := exists_unique_alpha
  exact ⟨a, ⟨ha, heq, exactly_six_simple_roots a ha heq⟩,
    fun b hb => hu b ⟨hb.1,hb.2.1⟩⟩

end WakhareSix
