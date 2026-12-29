import Shape

/-!
# Sufficient tests for atoms

For unimodality we only need a positive linear coefficient in each
possible factor. For log-concavity it is enough to use the first
curvature inequality in each factor. The quantified factors below need
not even be cyclotomic.
-/

namespace CycloData
open Polynomial

def start (P : ℤ[X]) : Prop :=
  P.coeff 0 = 1 ∧ 0 < P.coeff 1

def curvedStart (P : ℤ[X]) : Prop :=
  start P ∧ P.coeff 2 ≤ P.coeff 1 ^ 2

def excludesSplit (test : ℤ[X] → Prop) (P : ℤ[X]) : Prop :=
  ∀ A B : ℤ[X], test A → test B → P ≠ A * B

theorem start_of_rises (P : ℤ[X]) (h0 : P.coeff 0 = 1)
    (hdeg : 2 ≤ P.natDegree) (h : rises P P.natDegree) : start P := by
  have h1 := h 0 hdeg
  unfold start
  refine ⟨h0, ?_⟩
  change P.coeff 0 ≤ P.coeff 1 at h1
  omega

theorem curvedStart_of_concave (P : ℤ[X]) (h : start P)
    (hl : logConcave P P.natDegree false) : curvedStart P := by
  refine ⟨h, ?_⟩
  by_cases hdeg : 2 ≤ P.natDegree
  · have h1 := hl 0 hdeg
    change P.coeff 0 * P.coeff 2 ≤ P.coeff 1 ^ 2 at h1
    rwa [h.1, one_mul] at h1
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < 2)]
    exact sq_nonneg _

theorem first_product (A B : ℤ[X]) (ha : start A) (hb : start B) :
    (A * B).coeff 1 = A.coeff 1 + B.coeff 1 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, ha.1, hb.1, add_comm]

theorem second_product (A B : ℤ[X]) (ha : start A) (hb : start B) :
    (A * B).coeff 2 = B.coeff 2 + A.coeff 1 * B.coeff 1 + A.coeff 2 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, ha.1, hb.1]

theorem linear_obstruction (P : ℤ[X]) (hp : P.coeff 1 = 1) :
    excludesSplit start P := by
  intro A B ha hb h
  rw [h, first_product A B ha hb] at hp
  have := ha.2
  have := hb.2
  omega

theorem saturation_obstruction (P : ℤ[X])
    (hp : P.coeff 1 ^ 2 - P.coeff 1 + 1 < P.coeff 2) :
    excludesSplit curvedStart P := by
  intro A B ha hb h
  rw [h, first_product A B ha.1 hb.1, second_product A B ha.1 hb.1] at hp
  have at1 : 0 ≤ A.coeff 1 - 1 := by have := ha.1.2; omega
  have bt1 : 0 ≤ B.coeff 1 - 1 := by have := hb.1.2; omega
  nlinarith only [hp, ha.2, hb.2, mul_nonneg at1 bt1]

end CycloData
