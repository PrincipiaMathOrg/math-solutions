import SignGap

/-!
# A finite set of 44 distinct moduli and the exact role of classification

The cardinality and the equality at every member are unconditional.
Only the last reverse inclusion assumes the class-number-two list.
-/
namespace Principia.MathDB.ChamberlandDilcher

def mixedPairs : List (ℕ × ℕ) :=
  [(5,3),(5,7),(17,3),(13,7),(5,23),(41,3),
   (17,11),(5,47),(89,3),(13,31),(61,7)]

theorem mem_mixedPairs (p q : ℕ) :
    (p,q) ∈ mixedPairs ↔ listedPair p q := by
  simp [mixedPairs, listedPair]

def equalityList : List ℕ := mixedPairs.flatMap fun z =>
  [z.1*z.2, z.1^2*z.2, z.1*z.2^2, z.1^2*z.2^2]

def equalityModuli : Finset ℕ := equalityList.toFinset

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
theorem equalityModuli_card : equalityModuli.card = 44 := by
  have h : equalityList.Nodup := by decide +kernel
  rw [equalityModuli, List.toFinset_card_of_nodup h]
  rfl

def reachesFour (n : ℕ) : Prop :=
  ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ p%4 = 1 ∧ q%4 = 3 ∧
    n = p^(a+1)*q^(b+1) ∧ signGap p q a b = 4

theorem listed_reachesFour (n : ℕ) (hn : n ∈ equalityModuli) : reachesFour n := by
  rw [equalityModuli, List.mem_toFinset, equalityList, List.mem_flatMap] at hn
  obtain ⟨⟨p,q⟩,hpq,h⟩ := hn
  have hlist := (mem_mixedPairs p q).mp hpq
  have hpr : p.Prime ∧ q.Prime ∧ p%4=1 ∧ q%4=3 := by
    have ht : ∀ z ∈ mixedPairs, Nat.Prime z.1 ∧ Nat.Prime z.2 ∧
        z.1%4 = 1 ∧ z.2%4 = 3 := by decide +kernel
    exact ht _ hpq
  obtain ⟨hp,hq,hp4,hq4⟩ := hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨p,q,0,0,hp,hq,hp4,hq4,by simp,listed_signGap p q 0 0 hlist (by decide) (by decide)⟩
  · exact ⟨p,q,1,0,hp,hq,hp4,hq4,by simp,listed_signGap p q 1 0 hlist (by decide) (by decide)⟩
  · exact ⟨p,q,0,1,hp,hq,hp4,hq4,by simp,listed_signGap p q 0 1 hlist (by decide) (by decide)⟩
  · exact ⟨p,q,1,1,hp,hq,hp4,hq4,rfl,listed_signGap p q 1 1 hlist (by decide) (by decide)⟩

/-- The only input needed for the converse is the mixed case of the
class-number-two classification (Baker, Stark). -/
theorem reachesFour_iff_of_classification
    (classification : ∀ p q : ℕ, p.Prime → q.Prime → p%4 = 1 → q%4 = 3 →
      hStar (p*q) = 2 → listedPair p q) (n : ℕ) :
    reachesFour n ↔ n ∈ equalityModuli := by
  refine ⟨?_,listed_reachesFour n⟩
  rintro ⟨p,q,a,b,hp,hq,hp4,hq4,rfl,h⟩
  obtain ⟨ha,hb,h2⟩ := (signGap_four_iff p q a b hp hq hp4 hq4).mp h
  rw [equalityModuli, List.mem_toFinset, equalityList, List.mem_flatMap]
  refine ⟨(p,q),(mem_mixedPairs p q).mpr (classification p q hp hq hp4 hq4 h2),?_⟩
  have a01 : a=0 ∨ a=1 := by omega
  have b01 : b=0 ∨ b=1 := by omega
  rcases a01 with rfl|rfl <;> rcases b01 with rfl|rfl <;> simp

end Principia.MathDB.ChamberlandDilcher
