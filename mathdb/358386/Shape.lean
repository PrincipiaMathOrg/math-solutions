import Orders
import Mathlib.Tactic.Linarith

/-!
# Shape and irreducibility certificates

We state the coefficient conditions directly on integer polynomials.
A factorization in the nonnegative monoid may have internal zeroes.
The impossibility results below concern the indicated smaller classes.
-/

namespace CycloData

open Polynomial

theorem orders_of_roots (ns : List ℕ) (hn : ∀ n ∈ ns, 0 < n)
    (z : ℂ) (hz : ((cg ns).map (Int.castRingHom ℂ)).IsRoot z) :
    ∃ n ∈ ns, IsPrimitiveRoot z n := by
  induction ns with
  | nil => simp [cg, IsRoot] at hz
  | cons n ns ih =>
    change ((cyclotomic n ℤ * cg ns).map _).IsRoot z at hz
    rw [Polynomial.map_mul, map_cyclotomic] at hz
    simp only [IsRoot, eval_mul, mul_eq_zero] at hz
    rcases hz with hz | hz
    · exact ⟨n, List.mem_cons_self, (isRoot_cyclotomic_iff_charZero
        (hn n List.mem_cons_self)).mp hz⟩
    · obtain ⟨m, hm, hr⟩ := ih (fun m hm => hn m (List.mem_cons_of_mem _ hm)) hz
      exact ⟨m, List.mem_cons_of_mem _ hm, hr⟩

def rises (P : ℤ[X]) (d : ℕ) : Prop :=
  ∀ j : ℕ, 2*(j+1) ≤ d → P.coeff j ≤ P.coeff (j+1)

def curvature (strict : Bool) (u v w : ℤ) : Prop :=
  if strict then u*w < v^2 else u*w ≤ v^2

instance (s : Bool) (u v w : ℤ) : Decidable (curvature s u v w) := by
  unfold curvature
  infer_instance

def logConcave (P : ℤ[X]) (d : ℕ) (strict : Bool) : Prop :=
  ∀ j : ℕ, j+2 ≤ d → curvature strict (P.coeff j) (P.coeff (j+1)) (P.coeff (j+2))

structure Example (ns : List ℕ) (d : ℕ) (lc strict : Bool) : Prop where
  degree : (cg ns).natDegree = d
  monic : (cg ns).Monic
  constant : (cg ns).coeff 0 = 1
  roots : ∀ z : ℂ, ((cg ns).map (Int.castRingHom ℂ)).IsRoot z →
    ∃ n ∈ ns, 1 < n ∧ ¬ n.Prime ∧ IsPrimitiveRoot z n
  prime_free : ∀ p : ℕ, p.Prime → ¬ cyclotomic p ℤ ∣ cg ns
  positive : ∀ j ≤ d, 0 < (cg ns).coeff j
  reciprocal : ∀ j ≤ d, (cg ns).coeff (d-j) = (cg ns).coeff j
  unimodal : rises (cg ns) d
  concave : lc = true → logConcave (cg ns) d strict

def shapeOK (f : List ℤ) (d : ℕ) (lc strict : Bool) : Bool :=
  decide (f.length = d+1) && decide (atIndex f 0 = 1) &&
  (List.range (d+1)).all fun j =>
    decide (0 < atIndex f j) &&
    decide (atIndex f (d-j) = atIndex f j) &&
    decide (2*(j+1) ≤ d → atIndex f j ≤ atIndex f (j+1)) &&
    decide (lc = true → j+2 ≤ d →
      curvature strict (atIndex f j) (atIndex f (j+1)) (atIndex f (j+2)))

theorem certify (ns : List ℕ) (f : List ℤ) (d : ℕ) (lc strict : Bool)
    (heq : reprPoly f = cg ns)
    (hns : ∀ n ∈ ns, 1 < n ∧ ¬ n.Prime)
    (ok : shapeOK f d lc strict = true) :
    Example ns d lc strict := by
  simp only [shapeOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at ok
  obtain ⟨⟨hlen, hzero⟩, hall⟩ := ok
  have hcoeff (j : ℕ) : (cg ns).coeff j = atIndex f j := by
    rw [← heq, repr_coeff]
  have hpos (n : ℕ) (hn : n ∈ ns) : 0 < n := by
    have := (hns n hn).1
    omega
  refine ⟨?_, cg_monic ns, (hcoeff 0).trans hzero, ?_,
    no_prime ns (fun n hn => ⟨hpos n hn, (hns n hn).2⟩), ?_, ?_, ?_, ?_⟩
  · apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [hcoeff, atIndex, List.getElem?_eq_none (by omega)]
      rfl
    · rw [hcoeff]
      exact ne_of_gt (hall d (by omega)).1.1.1
  · intro z hz
    obtain ⟨n, hn, hr⟩ := orders_of_roots ns hpos z hz
    exact ⟨n, hn, (hns n hn).1, (hns n hn).2, hr⟩
  · intro j hj
    rw [hcoeff]
    exact (hall j (by omega)).1.1.1
  · intro j hj
    rw [hcoeff, hcoeff]
    exact (hall j (by omega)).1.1.2
  · intro j hj
    rw [hcoeff, hcoeff]
    exact (hall j (by omega)).1.2 hj
  · intro hl j hj
    rw [hcoeff, hcoeff, hcoeff]
    exact (hall j (by omega)).2 hl hj

end CycloData
