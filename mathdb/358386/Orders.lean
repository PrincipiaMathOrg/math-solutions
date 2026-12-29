import Lists

/-!
# Checking a finite table of cyclotomic polynomials
Use the monic divisor identity, then the irreducibility of the
cyclotomic polynomials in the integer polynomial ring.
-/

namespace CycloData
open Polynomial

def proper (n : ℕ) : List ℕ :=
  (List.range n).filter (fun i => decide (i ∣ n))

theorem proper_mem {i n : ℕ} : i ∈ proper n ↔ i ∣ n ∧ i < n := by
  simp [proper, and_comm]

theorem proper_prod (n : ℕ) :
    ((proper n).map (fun i => cyclotomic i ℤ)).prod =
      ∏ i ∈ n.properDivisors, cyclotomic i ℤ := by
  have hn : (proper n).Nodup := List.nodup_range.filter _
  have he : (proper n).toFinset = n.properDivisors := by
    ext i
    rw [List.mem_toFinset, proper_mem, Nat.mem_properDivisors]
  rw [← he, List.prod_toFinset _ hn]

def tableOK (indices : List ℕ) (table : ℕ → List ℤ) : Bool :=
  indices.all fun n =>
    decide (0 < n) && (proper n).all (fun i => indices.contains i) &&
    (times (table n) (multiplyAll ((proper n).map table)) == xm1 n)

theorem table_sound (indices : List ℕ) (table : ℕ → List ℤ)
    (ok : tableOK indices table = true) (n : ℕ) (hn : n ∈ indices) :
    reprPoly (table n) = cyclotomic n ℤ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have step := List.all_eq_true.mp ok n hn
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.contains_iff_mem, beq_iff_eq] at step
    obtain ⟨⟨hpos, closed⟩, hcoeff⟩ := step
    have hmap : (((proper n).map table).map reprPoly) =
        ((proper n).map (fun i => cyclotomic i ℤ)) := by
      rw [List.map_map]
      exact List.map_congr_left fun i hi => ih i (proper_mem.mp hi).2 (closed i hi)
    have h := congrArg reprPoly hcoeff
    rw [repr_times, repr_multiplyAll, hmap, proper_prod, repr_xm1 hpos] at h
    exact (eq_cyclotomic_iff hpos _).mpr h

noncomputable def cg (ns : List ℕ) : ℤ[X] :=
  (ns.map fun n => cyclotomic n ℤ).prod

theorem repr_cg (indices : List ℕ) (table : ℕ → List ℤ)
    (ok : tableOK indices table = true) (ns : List ℕ)
    (hn : ∀ n ∈ ns, n ∈ indices) :
    reprPoly (multiplyAll (ns.map table)) = cg ns := by
  rw [repr_multiplyAll, List.map_map, cg]
  exact congrArg List.prod (List.map_congr_left fun n h =>
    table_sound indices table ok n (hn n h))

theorem cg_monic (ns : List ℕ) : (cg ns).Monic := by
  induction ns with
  | nil => simp [cg]
  | cons n ns ih =>
    change (cyclotomic n ℤ * cg ns).Monic
    exact (cyclotomic.monic n ℤ).mul ih

theorem index_of_dvd (ns : List ℕ) (hns : ∀ n ∈ ns, 0 < n)
    (p : ℕ) (hp : 0 < p) (hd : cyclotomic p ℤ ∣ cg ns) : p ∈ ns := by
  obtain ⟨Q, hQ, hdiv⟩ := (cyclotomic.irreducible hp).prime.dvd_prod_iff.mp hd
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hQ
  have he : p = n := cyclotomic_injective <|
    eq_of_monic_of_associated (cyclotomic.monic p ℤ) (cyclotomic.monic n ℤ) <|
    (cyclotomic.irreducible hp).associated_of_dvd
      (cyclotomic.irreducible (hns n hn)) hdiv
  exact he.symm ▸ hn

theorem no_prime (ns : List ℕ) (hns : ∀ n ∈ ns, 0 < n ∧ ¬ n.Prime) :
    ∀ p : ℕ, p.Prime → ¬ cyclotomic p ℤ ∣ cg ns := by
  intro p hp hd
  exact (hns p (index_of_dvd ns (fun n hn => (hns n hn).1) p hp.pos hd)).2 hp

end CycloData
