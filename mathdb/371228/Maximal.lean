import Blocks

/-!
Maximality criterion for the stride-two blocks. The extra hypothesis says
that after a jump of size two, no later edge is flat.
-/

namespace Blocks

variable {n : ℕ} (S : Staircase n)

def Separated : Prop :=
  ∀ i j : ℕ, i < j → j < n → S.c (i + 1) = S.c i + 2 →
    S.c j < S.c (j + 1)

/-- Missing levels two apart have consecutive crossing edges. -/
theorem adjacent_missing_crossings (hsep : Separated S) (y r₁ r₂ : ℕ)
    (hy₁ : Missing S y) (_hy₂ : Missing S (y + 2))
    (hr₁ : r₁ < n) (hr₂ : r₂ < n)
    (ha₁ : S.c r₁ = y - 1) (hb₁ : S.c (r₁ + 1) = y + 1)
    (ha₂ : S.c r₂ = y + 1) (hb₂ : S.c (r₂ + 1) = y + 3) :
    r₂ = r₁ + 1 := by
  have hypos : 1 ≤ y := hy₁.1
  have horder : r₁ < r₂ := by
    by_contra hge
    have hmono := S.mono (show r₂ + 1 ≤ r₁ + 1 by omega)
    have hmono' := S.mono (show r₂ ≤ r₁ by omega)
    by_cases heq : r₂ = r₁
    · rw [heq] at ha₂
      omega
    · have hle : r₂ + 1 ≤ r₁ := by omega
      have hm := S.mono hle
      omega
  have hmin : r₁ + 1 ≤ r₂ := by omega
  by_contra hne
  have hstrict : r₁ + 1 < r₂ := by omega
  have hjump : S.c (r₁ + 1) = S.c r₁ + 2 := by omega
  have hnotflat := hsep r₁ (r₁ + 1) (by omega) (by omega) hjump
  have hnotflat' : S.c (r₁ + 1) < S.c (r₁ + 2) := by
    simpa [Nat.add_assoc] using hnotflat
  have hm := S.mono (show r₁ + 2 ≤ r₂ by omega)
  omega

/-- Adjacent missing levels belong to the same reflected block. -/
theorem adjacent_missing_same_bucket (hsep : Separated S) (y : ℕ)
    (hy₁ : Missing S y) (hy₂ : Missing S (y + 2)) :
    ∃ j, Block S j y ∧ Block S j (y + 2) := by
  obtain ⟨r₁, hr₁, ha₁, hb₁⟩ := missing_skip S y hy₁
  obtain ⟨r₂, hr₂, ha₂, hb₂⟩ := missing_skip S (y + 2) hy₂
  have ha₂' : S.c r₂ = y + 1 := by omega
  have hb₂' : S.c (r₂ + 1) = y + 3 := by omega
  have hr : r₂ = r₁ + 1 := adjacent_missing_crossings S hsep y r₁ r₂
    hy₁ hy₂ hr₁ hr₂ ha₁ hb₁ ha₂' hb₂'
  have hdata₁ := crossing_inverse S y r₁ hy₁ hr₁ ha₁ hb₁
  have hdata₂ := crossing_inverse S (y + 2) r₂ hy₂ hr₂ ha₂ hb₂
  change Flat S (S.c (n - r₁)) (n - r₁) ∧
    imageLevel (n := n) (S.c (n - r₁)) (n - r₁) = y at hdata₁
  change Flat S (S.c (n - r₂)) (n - r₂) ∧
    imageLevel (n := n) (S.c (n - r₂)) (n - r₂) = y + 2 at hdata₂
  have hidx : n - r₂ = (n - r₁) - 1 := by omega
  have hj : S.c (n - r₂) = S.c (n - r₁) := by
    rw [hidx]
    exact hdata₁.1.2.2.2.2.1.trans hdata₁.1.2.2.2.2.2.symm
  refine ⟨S.c (n - r₁), ⟨n - r₁, hdata₁.1, hdata₁.2.symm⟩, ?_⟩
  refine ⟨n - r₂, ?_, ?_⟩
  · simpa only [←hj] using hdata₂.1
  · simpa only [←hj] using hdata₂.2.symm

theorem block_unique (j₁ j₂ y : ℕ)
    (h₁ : Block S j₁ y) (h₂ : Block S j₂ y) : j₁ = j₂ := by
  obtain ⟨k₁, hf₁, hm₁⟩ := h₁
  obtain ⟨k₂, hf₂, hm₂⟩ := h₂
  exact (reflected_unique S j₁ k₁ j₂ k₂ hf₁ hf₂ (by omega)).1

/-- At both ends of an explicitly bounded block, the next level of the
same parity is occupied (when that level lies in the relevant range). -/
theorem block_neighbors_not_missing (hsep : Separated S) (j lo hi : ℕ)
    (hlo : Flat S j lo) (hhi : Flat S j hi)
    (hbound : ∀ k, Flat S j k → lo ≤ k ∧ k ≤ hi) :
    ¬ Missing S (imageLevel (n := n) j hi - 2) ∧
    ¬ Missing S (imageLevel (n := n) j lo + 2) := by
  let L := imageLevel (n := n) j hi
  let U := imageLevel (n := n) j lo
  have hL : Block S j L := ⟨hi, hhi, rfl⟩
  have hU : Block S j U := ⟨lo, hlo, rfl⟩
  have hLmissing : Missing S L := block_missing S j L hL
  have hUmissing : Missing S U := block_missing S j U hU
  constructor
  · intro hbelow
    have hstep : L - 2 + 2 = L := by
      have hp := hbelow.1
      omega
    obtain ⟨j', hbelowblock, hLblock⟩ :=
      adjacent_missing_same_bucket S hsep (L - 2) hbelow
        (by rw [hstep]; exact hLmissing)
    have hj : j' = j := block_unique S j' j L
      (by simpa only [hstep] using hLblock) hL
    subst j'
    have hinterval := (block_exact_interval S j lo hi hlo hhi hbound (L - 2)).1
      hbelowblock
    dsimp [L] at hinterval
    omega
  · intro habove
    obtain ⟨j', hUblock, haboveblock⟩ :=
      adjacent_missing_same_bucket S hsep U hUmissing habove
    have hj : j' = j := block_unique S j' j U hUblock hU
    subst j'
    have hinterval := (block_exact_interval S j lo hi hlo hhi hbound (U + 2)).1
      haboveblock
    dsimp [U] at hinterval
    omega

end Blocks
