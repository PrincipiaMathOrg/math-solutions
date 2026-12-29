import LowSigns
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace WakhareSix

theorem alpha_bounds (a : ℝ) (ha : 0 < a)
    (heq : a ^ 30 * (1 + a) = 1) :
    97752 < 100000 * a ∧ 100000 * a < 97753 :=
  alpha_bounds_aux a ha heq

theorem alpha_exists_unique :
    ∃! a : ℝ, 0 < a ∧ a ^ 30 * (1 + a) = 1 :=
  exists_unique_alpha

private theorem poly_continuous (a : ℝ) : Continuous (poly a) := by
  unfold poly h
  fun_prop

private theorem root_pos_neg (a l r : ℝ) (hlr : l < r)
    (hl : 0 < poly a l) (hr : poly a r < 0) :
    ∃ x : ℝ, l < x ∧ x < r ∧ poly a x = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (poly a r) (poly a l) :=
    ⟨le_of_lt hr, le_of_lt hl⟩
  obtain ⟨x, hx, hzero⟩ :=
    (intermediate_value_Icc' (le_of_lt hlr)
      (poly_continuous a).continuousOn) hmem
  refine ⟨x, ?_, ?_, hzero⟩
  · by_contra hn
    have he : x = l := le_antisymm (le_of_not_gt hn) hx.1
    rw [he] at hzero
    linarith
  · by_contra hn
    have he : x = r := le_antisymm hx.2 (le_of_not_gt hn)
    rw [he] at hzero
    linarith

private theorem root_neg_pos (a l r : ℝ) (hlr : l < r)
    (hl : poly a l < 0) (hr : 0 < poly a r) :
    ∃ x : ℝ, l < x ∧ x < r ∧ poly a x = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (poly a l) (poly a r) :=
    ⟨le_of_lt hl, le_of_lt hr⟩
  obtain ⟨x, hx, hzero⟩ :=
    (intermediate_value_Icc (le_of_lt hlr)
      (poly_continuous a).continuousOn) hmem
  refine ⟨x, ?_, ?_, hzero⟩
  · by_contra hn
    have he : x = l := le_antisymm (le_of_not_gt hn) hx.1
    rw [he] at hzero
    linarith
  · by_contra hn
    have he : x = r := le_antisymm hx.2 (le_of_not_gt hn)
    rw [he] at hzero
    linarith

theorem six_lower (a : ℝ) (ha : 0 < a)
    (heq : a ^ 30 * (1 + a) = 1) :
    ∃ x₁ x₂ x₃ x₄ x₅ x₆ : ℝ,
      0 < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ < x₄ ∧
      x₄ < x₅ ∧ x₅ < x₆ ∧ x₆ < 1 ∧
      poly a x₁ = 0 ∧ poly a x₂ = 0 ∧ poly a x₃ = 0 ∧
      poly a x₄ = 0 ∧ poly a x₅ = 0 ∧ poly a x₆ = 0 := by
  obtain ⟨s₀, s₁, s₂, s₃, s₄, s₅, s₆⟩ := seven_signs a ha heq
  obtain ⟨x₁, h₁l, h₁r, z₁⟩ :=
    root_pos_neg a 0 (1 / 3) (by norm_num) s₀ s₁
  obtain ⟨x₂, h₂l, h₂r, z₂⟩ :=
    root_neg_pos a (1 / 3) (1 / 2) (by norm_num) s₁ s₂
  obtain ⟨x₃, h₃l, h₃r, z₃⟩ :=
    root_pos_neg a (1 / 2) (2 / 3) (by norm_num) s₂ s₃
  obtain ⟨x₄, h₄l, h₄r, z₄⟩ :=
    root_neg_pos a (2 / 3) (5 / 7) (by norm_num) s₃ s₄
  obtain ⟨x₅, h₅l, h₅r, z₅⟩ :=
    root_pos_neg a (5 / 7) (20 / 27) (by norm_num) s₄ s₅
  obtain ⟨x₆, h₆l, h₆r, z₆⟩ :=
    root_neg_pos a (20 / 27) (3 / 4) (by norm_num) s₅ s₆
  exact ⟨x₁, x₂, x₃, x₄, x₅, x₆, h₁l,
    lt_trans h₁r h₂l, lt_trans h₂r h₃l,
    lt_trans h₃r h₄l, lt_trans h₄r h₅l,
    lt_trans h₅r h₆l,
    lt_trans h₆r (by norm_num : (3 / 4 : ℝ) < 1),
    z₁, z₂, z₃, z₄, z₅, z₆⟩

end WakhareSix
