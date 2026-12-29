import SixSimple

namespace WakhareSix

theorem six_in_set {s : Set ℝ} (hs : s.Finite) {x₁ x₂ x₃ x₄ x₅ x₆ : ℝ}
    (h₁ : x₁ < x₂) (h₂ : x₂ < x₃) (h₃ : x₃ < x₄) (h₄ : x₄ < x₅) (h₅ : x₅ < x₆)
    (m₁ : x₁ ∈ s) (m₂ : x₂ ∈ s) (m₃ : x₃ ∈ s) (m₄ : x₄ ∈ s) (m₅ : x₅ ∈ s)
    (m₆ : x₆ ∈ s) : 6 ≤ s.ncard := by
  let t : Finset ℝ := {x₁, x₂, x₃, x₄, x₅, x₆}
  have ht : (↑t : Set ℝ) ⊆ s := by
    intro x hx
    simp only [t, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hc : t.card = 6 := by
    unfold t
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    all_goals repeat' first | constructor | linarith
  have h := Set.ncard_le_ncard ht hs
  rwa [Set.ncard_coe_finset, hc] at h

theorem ordered_lower {a : ℝ} (ha : bounds a) {x₁ x₂ x₃ x₄ x₅ x₆ : ℝ}
    (h₀ : 0 < x₁) (h₁ : x₁ < x₂) (h₂ : x₂ < x₃) (h₃ : x₃ < x₄) (h₄ : x₄ < x₅)
    (h₅ : x₅ < x₆) (h₆ : x₆ < 1) (z₁ : poly a x₁ = 0) (z₂ : poly a x₂ = 0)
    (z₃ : poly a x₃ = 0) (z₄ : poly a x₄ = 0) (z₅ : poly a x₅ = 0) (z₆ : poly a x₆ = 0) :
    6 ≤ (interiorRoots a).ncard := by
  refine six_in_set (interior_finite ha) h₁ h₂ h₃ h₄ h₅
    ⟨h₀, ?_, z₁⟩ ⟨?_, ?_, z₂⟩ ⟨?_, ?_, z₃⟩ ⟨?_, ?_, z₄⟩ ⟨?_, ?_, z₅⟩ ⟨?_, h₆, z₆⟩
  all_goals linarith only [h₀,h₁,h₂,h₃,h₄,h₅,h₆]

end WakhareSix
