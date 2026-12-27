import GarciaClass

/-!
# Chamberland and Dilcher, Section 7

Theorem names track arXiv:2510.04387v1. In (7.1) the sign of the second
class number inside the outer bracket is corrected. The printed version
is also evaluated separately at N=15.

GarciaClass imports Sil's complete-residue formula in Proof.lean. Its
closed_formula and orderClassNumberFormula are the inputs for the
class and conductor identities. See README.md for the pinned sources.
-/
namespace Principia.MathDB.ChamberlandDilcher
open SquareResidue
open Principia.MathDB.Problem357173
open Finset

theorem residueSum_three : residueSum 3 = 2 := by
  norm_num [residueSum, Finset.sum_range_succ]

theorem residueSum_fifteen : residueSum 15 = 70 := by
  norm_num [residueSum, Finset.sum_range_succ]

theorem squarePart_three : squarePart 3 = 1 := by
  have hs : Squarefree (3 : ℕ) := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    have hp2 := hp.two_le
    have hb := Nat.le_of_dvd (by omega : 0 < 3) hd
    nlinarith
  have hu : IsUnit (Nat.floorRoot 2 3) := hs _ (by
    simpa [pow_two] using (Nat.floorRoot_pow_dvd (n := 2) (a := 3)))
  simpa [squarePart, Nat.isUnit_iff] using hu

theorem squarePart_fifteen : squarePart 15 = 1 := by
  have hs : Squarefree (15 : ℕ) := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    have hp2 := hp.two_le
    have hb := Nat.le_of_dvd (by omega : 0 < 15) hd
    have hp4 : p < 4 := by nlinarith
    interval_cases p <;> norm_num at hd
  have hu : IsUnit (Nat.floorRoot 2 15) := hs _ (by
    simpa [pow_two] using (Nat.floorRoot_pow_dvd (n := 2) (a := 15)))
  simpa [squarePart, Nat.isUnit_iff] using hu

theorem discriminantDivisors_three : discriminantDivisors 3 = {3} := by
  decide

theorem discriminantDivisors_fifteen : discriminantDivisors 15 = {3, 15} := by
  decide

theorem classRatio_three : 2 * classRatio (-3) = (1 / 3 : ℝ) := by
  have h := closed_formula 3
  rw [residueSum_three, squarePart_three, discriminantDivisors_three] at h
  simp at h
  linarith

theorem classRatio_fifteen : 2 * classRatio (-15) = (2 : ℝ) := by
  have h := closed_formula 15
  rw [residueSum_fifteen, squarePart_fifteen, discriminantDivisors_fifteen] at h
  simp at h
  rw [show classRatio (-3) = (1 / 6 : ℝ) by linarith [classRatio_three]] at h
  linarith

/-- Chamberland–Dilcher's h*(-d), including h*(-3)=1/3, expressed
directly through the proven ratio of the order class number and unit count. -/
noncomputable def hStar (d : ℕ) : ℝ := 2 * classRatio (-(d : ℤ))

theorem hStar_three : hStar 3 = (1 / 3 : ℝ) := classRatio_three
theorem hStar_fifteen : hStar 15 = (2 : ℝ) := classRatio_fifteen

/-- The exact all-modulus identity underlying the corrected sign of (7.1).
For a mixed prime-power modulus, its square part is p^⌊α/2⌋q^⌊β/2⌋;
the divisor sum is the order-class-number expression before collecting conductors. -/
theorem residueSum_normalized (n : ℕ) (hp : 0 < n) :
    (residueSum n : ℝ) / n =
      ((n : ℝ) - squarePart n) / 2 -
        ∑ d ∈ discriminantDivisors n, hStar d := by
  let _ : NeZero n := ⟨hp.ne'⟩
  have h := closed_formula n
  simp only [hStar, ← Finset.mul_sum] at *
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  apply (div_eq_iff hn).mpr
  linear_combination h

/-- Reindexing by fundamental discriminants and square conductors, using
the order-class-number theorem already proved in Proof.lean. -/
theorem residueSum_conductors (n : ℕ) (hp : 0 < n) :
    (residueSum n : ℝ) / n =
      ((n : ℝ) - squarePart n) / 2 -
        ∑ d ∈ fundamentalDivisors n,
          hStar d * ∑ s ∈ conductors n d, conductorCorrection d s := by
  let _ : NeZero n := ⟨hp.ne'⟩
  rw [residueSum_normalized n hp]
  have hc := collapse_order_sum (n := n) orderClassNumberFormula
  have hh : (∑ d ∈ discriminantDivisors n, hStar d) =
      ∑ d ∈ fundamentalDivisors n,
        hStar d * ∑ s ∈ conductors n d, conductorCorrection d s := by
    simp only [hStar, ← Finset.mul_sum]
    rw [hc]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    ring
  rw [hh]

/-- The square-conductor range is exactly the divisor set of the flooring
divisibility root of n/d. -/
theorem conductors_eq_divisors_root (n d : ℕ) (hn : 0 < n) (hd : d ∣ n) :
    conductors n d = (Nat.floorRoot 2 (n/d)).divisors := by
  have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have hq : 0 < n/d := Nat.div_pos (Nat.le_of_dvd hn hd) hdp
  ext s
  rw [mem_conductors hn hdp, Nat.mem_divisors]
  constructor
  · rintro ⟨hs, hds⟩
    exact ⟨Nat.pow_dvd_iff_dvd_floorRoot.mp
      ((Nat.dvd_div_iff_mul_dvd hd).mpr (by simpa [mul_comm] using hds)),
      (Nat.floorRoot_ne_zero.mpr ⟨by norm_num, hq.ne'⟩)⟩
  · rintro ⟨hs, _⟩
    have hs0 : 0 < s := Nat.pos_of_dvd_of_pos hs
      (Nat.pos_of_ne_zero (Nat.floorRoot_ne_zero.mpr ⟨by norm_num, hq.ne'⟩))
    exact ⟨hs0, by simpa [mul_comm] using
      ((Nat.dvd_div_iff_mul_dvd hd).mp (Nat.pow_dvd_iff_dvd_floorRoot.mpr hs))⟩

/-- The order-conductor correction is multiplicative in coprime conductors. -/
theorem conductorCorrection_mul_of_coprime (d s t : ℕ) (hs : s ≠ 0)
    (ht : t ≠ 0) (hcop : s.Coprime t) :
    conductorCorrection d (s*t) = conductorCorrection d s * conductorCorrection d t := by
  simp only [conductorCorrection, eulerProduct]
  rw [Nat.primeFactors_mul hs ht, Finset.prod_union hcop.disjoint_primeFactors]
  push_cast
  ring

/-- The conductor correction sum separates across distinct prime powers. -/
theorem conductorCorrection_sum_two_prime_powers (d p q A B : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (∑ s ∈ (p^A*q^B).divisors, conductorCorrection d s) =
      (∑ i ∈ Finset.range (A+1), conductorCorrection d (p^i)) *
      (∑ j ∈ Finset.range (B+1), conductorCorrection d (q^j)) := by
  have hc := Nat.coprime_pow_primes A B hp hq hpq
  calc
    _ = (∑ x ∈ (p^A).divisors, ∑ y ∈ (q^B).divisors,
          conductorCorrection d x * conductorCorrection d y) := by
      rw [hc.divisors_mul, Finset.sum_map]
      change (∑ z ∈ ((p^A).divisors ×ˢ (q^B).divisors).attach,
        conductorCorrection d (z.val.1 * z.val.2)) = _
      calc
        _ = ∑ z ∈ ((p^A).divisors ×ˢ (q^B).divisors),
            conductorCorrection d (z.1 * z.2) := Finset.sum_attach _ _
        _ = _ := by
          rw [Finset.sum_product]
          apply Finset.sum_congr rfl
          intro x hx
          apply Finset.sum_congr rfl
          intro y hy
          have hxcop : x.Coprime (q^B) :=
            hc.coprime_dvd_left (Nat.mem_divisors.mp hx).1
          have hxycop : x.Coprime y :=
            hxcop.coprime_dvd_right (Nat.mem_divisors.mp hy).1
          exact conductorCorrection_mul_of_coprime d x y
            (Nat.pos_of_mem_divisors hx).ne' (Nat.pos_of_mem_divisors hy).ne' hxycop
    _ = (∑ x ∈ (p^A).divisors, conductorCorrection d x) *
        (∑ y ∈ (q^B).divisors, conductorCorrection d y) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mul_sum]
    _ = _ := by rw [Nat.sum_divisors_prime_pow hp, Nat.sum_divisors_prime_pow hq]

theorem conductorCorrection_prime_pow (d p i : ℕ) (hp : p.Prime) (hi : 0 < i) :
    conductorCorrection d (p^i) =
      (p^i : ℝ) * (1 - fundamentalCharacter d p / p) := by
  simp [conductorCorrection, eulerProduct, Nat.primeFactors_pow p hi.ne',
    hp.primeFactors]

/-- Geometric polynomial U_p(k) in the source paper. -/
def geomU (p k : ℕ) : ℝ := ∑ i ∈ Finset.range k, (p : ℝ)^i

theorem geomU_closed (p k : ℕ) (hp : p.Prime) :
    geomU p k = ((p : ℝ)^k - 1) / ((p : ℝ) - 1) := by
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have h : p ≠ 1 := hp.ne_one
    exact sub_ne_zero.mpr (by exact_mod_cast h)
  apply (eq_div_iff hp1).mpr
  simpa [geomU] using (geom_sum_mul (p : ℝ) k)

theorem conductorCorrection_sum_prime_pow (d p k : ℕ) (hp : p.Prime) :
    (∑ i ∈ Finset.range (k+1), conductorCorrection d (p^i)) =
      geomU p (k+1) - fundamentalCharacter d p * geomU p k := by
  rw [Finset.sum_range_succ']
  have hzero : conductorCorrection d (p^0) = 1 := by
    simp [conductorCorrection, eulerProduct]
  rw [hzero]
  have hterm (i : ℕ) : conductorCorrection d (p^(i+1)) =
      (p:ℝ)^(i+1) - fundamentalCharacter d p * (p:ℝ)^i := by
    rw [conductorCorrection_prime_pow d p (i+1) hp (by omega)]
    have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp
    ring
  simp_rw [hterm]
  simp only [geomU, Finset.sum_range_succ']
  rw [Finset.sum_sub_distrib, Finset.mul_sum]
  ring

theorem fundamentalCharacter_zero_of_prime_dvd (d r : ℕ) (hr : r.Prime)
    (hrd : r ∣ d) (hd3 : d % 4 = 3) :
    fundamentalCharacter d r = 0 := by
  have hz : jacobiSym (r:ℤ) d = 0 := by
    apply (jacobiSym.eq_zero_iff).mpr
    constructor
    · omega
    · have hdiv : r ∣ Nat.gcd r d := Nat.dvd_gcd dvd_rfl hrd
      intro heq
      have heq' : Nat.gcd r d = 1 := by simpa [Int.gcd_eq_natAbs] using heq
      rw [heq'] at hdiv
      have hr1 : r ∣ 1 := hdiv
      exact hr.ne_one (Nat.dvd_one.mp hr1)
  simp [fundamentalCharacter, hd3, hz]

theorem squarePart_two_prime_powers (p q a b : ℕ) (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) :
    squarePart (p^a*q^b) = p^(a/2)*q^(b/2) := by
  simp [squarePart, Nat.floorRoot_def, Nat.factorization_mul, Nat.factorization_pow,
    hp.factorization, hq.factorization, hp.ne_zero, hq.ne_zero,
    Finsupp.floorDiv_def]
  have hmap : (Finsupp.mapRange (fun x : ℕ => x / 2) (by simp)
      (Finsupp.single p a + Finsupp.single q b)) =
      Finsupp.single p (a/2) + Finsupp.single q (b/2) := by
    ext r
    by_cases hrp : r = p
    · subst r
      simp [Finsupp.mapRange_apply, hpq]
    · by_cases hrq : r = q
      · subst r
        simp [Finsupp.mapRange_apply, hrp]
      · simp [Finsupp.mapRange_apply, hrp, hrq]
  rw [hmap]
  simp [Finsupp.prod_add_index, Finsupp.prod_single_index, pow_add]

/-- For odd positive arguments, the fundamental negative discriminants are
precisely the squarefree numbers congruent to three modulo four. -/
private theorem quotient_q (p q a b : ℕ) (hq : q ≠ 0) :
    (p^(a+1)*q^(b+1))/q = p^(a+1)*q^b := by
  calc
    _ = (q * (p^(a+1)*q^b))/q := by congr 1; simp only [pow_succ]; ring
    _ = _ := Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hq)

private theorem quotient_pq (p q a b : ℕ) (hp : p ≠ 0) (hq : q ≠ 0) :
    (p^(a+1)*q^(b+1))/(p*q) = p^a*q^b := by
  calc
    _ = ((p*q)*(p^a*q^b))/(p*q) := by congr 1; simp only [pow_succ]; ring
    _ = _ := Nat.mul_div_cancel_left _
      (mul_pos (Nat.pos_of_ne_zero hp) (Nat.pos_of_ne_zero hq))

theorem conductors_mixed_q (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    conductors (p^(a+1)*q^(b+1)) q =
      (p^((a+1)/2)*q^(b/2)).divisors := by
  have hn : 0 < p^(a+1)*q^(b+1) :=
    mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have hqdiv : q ∣ q^(b+1) := dvd_pow_self q (by omega)
  have hqd : q ∣ p^(a+1)*q^(b+1) := dvd_mul_of_dvd_right hqdiv _
  rw [conductors_eq_divisors_root _ q hn hqd,
    quotient_q p q a b hq.ne_zero]
  change (squarePart (p^(a+1)*q^b)).divisors = _
  rw [squarePart_two_prime_powers p q (a+1) b hp hq hpq]

theorem conductors_mixed_pq (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    conductors (p^(a+1)*q^(b+1)) (p*q) =
      (p^(a/2)*q^(b/2)).divisors := by
  have hn : 0 < p^(a+1)*q^(b+1) :=
    mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have hpdiv : p ∣ p^(a+1) := dvd_pow_self p (by omega)
  have hqdiv : q ∣ q^(b+1) := dvd_pow_self q (by omega)
  have hpqd : p*q ∣ p^(a+1)*q^(b+1) := mul_dvd_mul hpdiv hqdiv
  rw [conductors_eq_divisors_root _ (p*q) hn hpqd,
    quotient_pq p q a b hp.ne_zero hq.ne_zero]
  change (squarePart (p^a*q^b)).divisors = _
  rw [squarePart_two_prime_powers p q a b hp hq hpq]

theorem conductor_sum_mixed_q (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hq4 : q % 4 = 3) :
    (∑ s ∈ conductors (p^(a+1)*q^(b+1)) q, conductorCorrection q s) =
      (geomU p ((a+1)/2+1) -
        (jacobiSym (p:ℤ) q : ℝ) * geomU p ((a+1)/2)) *
        geomU q (b/2+1) := by
  rw [conductors_mixed_q p q a b hp hq hpq,
    conductorCorrection_sum_two_prime_powers q p q ((a+1)/2) (b/2) hp hq hpq,
    conductorCorrection_sum_prime_pow q p ((a+1)/2) hp,
    conductorCorrection_sum_prime_pow q q (b/2) hq]
  rw [fundamentalCharacter_zero_of_prime_dvd q q hq dvd_rfl hq4]
  simp [fundamentalCharacter, hq4]

theorem conductor_sum_mixed_pq (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp4 : p % 4 = 1) (hq4 : q % 4 = 3) :
    (∑ s ∈ conductors (p^(a+1)*q^(b+1)) (p*q),
      conductorCorrection (p*q) s) =
        geomU p (a/2+1) * geomU q (b/2+1) := by
  have hpq4 : (p*q)%4 = 3 := by rw [Nat.mul_mod, hp4, hq4]
  rw [conductors_mixed_pq p q a b hp hq hpq,
    conductorCorrection_sum_two_prime_powers (p*q) p q (a/2) (b/2) hp hq hpq,
    conductorCorrection_sum_prime_pow (p*q) p (a/2) hp,
    conductorCorrection_sum_prime_pow (p*q) q (b/2) hq]
  rw [fundamentalCharacter_zero_of_prime_dvd (p*q) p hp (dvd_mul_right p q) hpq4,
    fundamentalCharacter_zero_of_prime_dvd (p*q) q hq (dvd_mul_left q p) hpq4]
  simp

/-- The square part of a product of two distinct prime powers. -/
theorem odd_fundamental_iff (d : ℕ) (hodd : d % 2 = 1) :
    Int.IsFundamentalDiscr (-(d : ℤ)) ↔ d % 4 = 3 ∧ Squarefree d := by
  have hcast : ((d : ℤ) % 4) = ((d % 4 : ℕ) : ℤ) := by
    exact (Int.natCast_mod d 4).symm
  have hmod : (-(d : ℤ)) % 4 = 1 ↔ d % 4 = 3 := by omega
  have hnot : (-(d : ℤ)) % 4 ≠ 0 := by omega
  rw [Int.isFundamentalDiscr_iff_squarefree]
  simp [hnot, hmod, ← Int.squarefree_natAbs]

/-- Every squarefree divisor of two prime powers selects either prime,
both primes, or neither. -/
theorem squarefree_divisor_two_prime_powers (p q a b d : ℕ) (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (ha : 0 < a) (hb : 0 < b)
    (hs : Squarefree d) (hd : d ∣ p^a*q^b) :
    d = 1 ∨ d = p ∨ d = q ∨ d = p*q := by
  have hn0 : p^a*q^b ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero)
    (pow_ne_zero _ hq.ne_zero)
  have hpf : (p^a*q^b).primeFactors = {p,q} := by
    rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
      Nat.primeFactors_pow p ha.ne', Nat.primeFactors_pow q hb.ne',
      hp.primeFactors, hq.primeFactors]
    simp
  have hsub : d.primeFactors ⊆ {p,q} := by
    rw [← hpf]
    exact Nat.primeFactors_mono hd hn0
  have hm : d.primeFactors ∈ ({p,q} : Finset ℕ).powerset :=
    Finset.mem_powerset.mpr hsub
  simp [Finset.powerset_insert] at hm
  rcases hm with hleft | hpset | hpqset
  · rcases hleft with hzeroone | hqset
    · rcases hzeroone with hzero | hone
      · exact (hs.ne_zero hzero).elim
      · exact Or.inl hone
    · have h := Nat.prod_primeFactors_of_squarefree hs
      rw [hqset] at h
      simp at h
      exact Or.inr (Or.inr (Or.inl h.symm))
  · have h := Nat.prod_primeFactors_of_squarefree hs
    rw [← hpset] at h
    simp at h
    exact Or.inr (Or.inl h.symm)
  · have h := Nat.prod_primeFactors_of_squarefree hs
    rw [← hpqset] at h
    simp [hpq] at h
    exact Or.inr (Or.inr (Or.inr h.symm))

/-- Only -q and -pq occur as fundamental discriminants in the mixed
prime-power modulus p^a q^b when p=1 and q=3 modulo four. -/
theorem fundamentalDivisors_mixed (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 0 < a) (hb : 0 < b)
    (hp4 : p%4=1) (hq4 : q%4=3) :
    fundamentalDivisors (p^a*q^b) = {q,p*q} := by
  have hn0 : p^a*q^b ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero)
    (pow_ne_zero _ hq.ne_zero)
  have hpdiv : p ∣ p^a := dvd_pow_self p ha.ne'
  have hqdiv : q ∣ q^b := dvd_pow_self q hb.ne'
  have hqN : q ∣ p^a*q^b := dvd_mul_of_dvd_right hqdiv _
  have hpqN : p*q ∣ p^a*q^b := mul_dvd_mul hpdiv hqdiv
  have hpq4 : (p*q)%4 = 3 := by rw [Nat.mul_mod, hp4, hq4]
  have hp2 : p%2=1 := by omega
  have hq2 : q%2=1 := by omega
  have hpq2 : (p*q)%2=1 := by rw [Nat.mul_mod, hp2, hq2]
  have hNodd : Odd (p^a*q^b) := ((Nat.odd_iff.mpr hp2).pow).mul
    ((Nat.odd_iff.mpr hq2).pow)
  have hsPQ : Squarefree (p*q) := (Nat.squarefree_mul
    ((Nat.coprime_primes hp hq).mpr hpq)).mpr ⟨hp.squarefree,hq.squarefree⟩
  ext d
  simp only [fundamentalDivisors, Finset.mem_filter,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, hfund⟩
    have hodd : d%2=1 := Nat.odd_iff.mp
      (Odd.of_dvd_nat hNodd (Nat.mem_divisors.mp hd).1)
    have hds := (odd_fundamental_iff d hodd).mp hfund
    rcases squarefree_divisor_two_prime_powers p q a b d hp hq hpq ha hb hds.2
      (Nat.mem_divisors.mp hd).1 with h1 | hp' | hq' | hpq'
    · subst d; norm_num at hds
    · subst d; rw [hp4] at hds; norm_num at hds
    · exact Or.inl hq'
    · exact Or.inr hpq'
  · intro hm
    rcases hm with hq' | hpq'
    · subst d
      exact ⟨Nat.mem_divisors.mpr ⟨hqN,hn0⟩,
        (odd_fundamental_iff q hq2).mpr ⟨hq4,hq.squarefree⟩⟩
    · subst d
      exact ⟨Nat.mem_divisors.mpr ⟨hpqN,hn0⟩,
        (odd_fundamental_iff (p*q) hpq2).mpr ⟨hpq4,hsPQ⟩⟩

/-- In the two-3-mod-4 case, only -p and -q are fundamental. -/
theorem fundamentalDivisors_both_three (p q a b : ℕ) (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (ha : 0 < a) (hb : 0 < b)
    (hp4 : p%4=3) (hq4 : q%4=3) :
    fundamentalDivisors (p^a*q^b) = {p,q} := by
  have hn0 : p^a*q^b ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero)
    (pow_ne_zero _ hq.ne_zero)
  have hpdiv : p ∣ p^a := dvd_pow_self p ha.ne'
  have hqdiv : q ∣ q^b := dvd_pow_self q hb.ne'
  have hpN : p ∣ p^a*q^b := dvd_mul_of_dvd_left hpdiv _
  have hqN : q ∣ p^a*q^b := dvd_mul_of_dvd_right hqdiv _
  have hpq4 : (p*q)%4 = 1 := by rw [Nat.mul_mod, hp4, hq4]
  have hp2 : p%2=1 := by omega
  have hq2 : q%2=1 := by omega
  have hNodd : Odd (p^a*q^b) := ((Nat.odd_iff.mpr hp2).pow).mul
    ((Nat.odd_iff.mpr hq2).pow)
  ext d
  simp only [fundamentalDivisors, Finset.mem_filter,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, hfund⟩
    have hodd : d%2=1 := Nat.odd_iff.mp
      (Odd.of_dvd_nat hNodd (Nat.mem_divisors.mp hd).1)
    have hds := (odd_fundamental_iff d hodd).mp hfund
    rcases squarefree_divisor_two_prime_powers p q a b d hp hq hpq ha hb hds.2
      (Nat.mem_divisors.mp hd).1 with h1 | hp' | hq' | hpq'
    · subst d; norm_num at hds
    · exact Or.inl hp'
    · exact Or.inr hq'
    · subst d; rw [hpq4] at hds; norm_num at hds
  · intro hm
    rcases hm with hp' | hq'
    · subst d
      exact ⟨Nat.mem_divisors.mpr ⟨hpN,hn0⟩,
        (odd_fundamental_iff p hp2).mpr ⟨hp4,hp.squarefree⟩⟩
    · subst d
      exact ⟨Nat.mem_divisors.mpr ⟨hqN,hn0⟩,
        (odd_fundamental_iff q hq2).mpr ⟨hq4,hq.squarefree⟩⟩

/-- All-exponent mixed formula as two fundamental class terms. The remaining
finite sums are exactly the conductor factors of the displayed U-polynomials. -/
theorem corrected71_all_exponents_conductor_form (p q a b : ℕ) (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (ha : 0 < a) (hb : 0 < b)
    (hp4 : p%4=1) (hq4 : q%4=3) :
    (residueSum (p^a*q^b) : ℝ) / (p^a*q^b) =
      (((p^a*q^b : ℕ) : ℝ) - p^(a/2)*q^(b/2)) / 2 -
        (hStar q * ∑ s ∈ conductors (p^a*q^b) q, conductorCorrection q s +
         hStar (p*q) * ∑ s ∈ conductors (p^a*q^b) (p*q),
           conductorCorrection (p*q) s) := by
  have hn : 0 < p^a*q^b := mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b)
  have h := residueSum_conductors (p^a*q^b) hn
  rw [squarePart_two_prime_powers p q a b hp hq hpq,
    fundamentalDivisors_mixed p q a b hp hq hpq ha hb hp4 hq4] at h
  have hqne : q ≠ p*q := by
    intro heq
    have hq0 := hq.pos
    have hp1 := hp.two_le
    nlinarith
  simp [Finset.sum_pair hqne] at h
  convert h using 1; push_cast; ring

/-- The corrected full (7.1), with α=a+1 and β=b+1. `geomU r k`
is the source's U_r(k). The Jacobi symbol here is the Legendre symbol
because q is prime. The sign before the h*(-pq) term is positive. -/
theorem corrected71_full (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp4 : p%4=1) (hq4 : q%4=3) :
    (residueSum (p^(a+1)*q^(b+1)) : ℝ) / (p^(a+1)*q^(b+1)) =
      (((p^(a+1)*q^(b+1) : ℕ) : ℝ) -
         p^((a+1)/2)*q^((b+1)/2)) / 2 -
      geomU q (b/2+1) *
        ((geomU p ((a+1)/2+1) -
           (jacobiSym (p:ℤ) q : ℝ) * geomU p ((a+1)/2)) * hStar q +
          geomU p (a/2+1) * hStar (p*q)) := by
  have h := corrected71_all_exponents_conductor_form p q (a+1) (b+1)
    hp hq hpq (by omega) (by omega) hp4 hq4
  rw [conductor_sum_mixed_q p q a b hp hq hpq hq4,
    conductor_sum_mixed_pq p q a b hp hq hpq hp4 hq4] at h
  convert h using 1; push_cast; ring

/-- The all-exponent conductor form for two primes congruent to three. -/
theorem corrected72_all_exponents_conductor_form (p q a b : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 0 < a) (hb : 0 < b) (hp4 : p%4=3) (hq4 : q%4=3) :
    (residueSum (p^a*q^b) : ℝ) / (p^a*q^b) =
      (((p^a*q^b : ℕ) : ℝ) - p^(a/2)*q^(b/2)) / 2 -
        (hStar p * ∑ s ∈ conductors (p^a*q^b) p, conductorCorrection p s +
         hStar q * ∑ s ∈ conductors (p^a*q^b) q,
           conductorCorrection q s) := by
  have hn : 0 < p^a*q^b := mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b)
  have h := residueSum_conductors (p^a*q^b) hn
  rw [squarePart_two_prime_powers p q a b hp hq hpq,
    fundamentalDivisors_both_three p q a b hp hq hpq ha hb hp4 hq4] at h
  simp [Finset.sum_pair hpq] at h
  convert h using 1; push_cast; ring

theorem jacobi_three_reciprocity_real (p q : ℕ)
    (hp4 : p%4=3) (hq4 : q%4=3) :
    (jacobiSym (q:ℤ) p : ℝ) = -(jacobiSym (p:ℤ) q : ℝ) := by
  have h := jacobiSym.quadratic_reciprocity_three_mod_four hq4 hp4
  exact_mod_cast h

/-- Formula (7.2), with α=a+1 and β=b+1. The plus signs in each
conductor bracket follow from quadratic reciprocity for two 3-mod-4 primes. -/
theorem conjecture72_full (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp4 : p%4=3) (hq4 : q%4=3) :
    (residueSum (p^(a+1)*q^(b+1)) : ℝ) / (p^(a+1)*q^(b+1)) =
      (((p^(a+1)*q^(b+1) : ℕ) : ℝ) -
         p^((a+1)/2)*q^((b+1)/2)) / 2 -
        (geomU p (a/2+1) *
           (geomU q ((b+1)/2+1) +
             (jacobiSym (p:ℤ) q : ℝ) * geomU q ((b+1)/2)) * hStar p +
         geomU q (b/2+1) *
           (geomU p ((a+1)/2+1) +
             (jacobiSym (q:ℤ) p : ℝ) * geomU p ((a+1)/2)) * hStar q) := by
  have h := corrected72_all_exponents_conductor_form p q (a+1) (b+1)
    hp hq hpq (by omega) (by omega) hp4 hq4
  have hP : (∑ s ∈ conductors (p^(a+1)*q^(b+1)) p,
      conductorCorrection p s) =
      (geomU q ((b+1)/2+1) -
        (jacobiSym (q:ℤ) p : ℝ) * geomU q ((b+1)/2)) *
        geomU p (a/2+1) := by
    simpa [mul_comm] using
      (conductor_sum_mixed_q q p b a hq hp hpq.symm hp4)
  rw [hP, conductor_sum_mixed_q p q a b hp hq hpq hq4] at h
  have hr1 := jacobi_three_reciprocity_real p q hp4 hq4
  have hr2 := jacobi_three_reciprocity_real q p hq4 hp4
  have hb1 : geomU q ((b+1)/2+1) -
      (jacobiSym (q:ℤ) p : ℝ) * geomU q ((b+1)/2) =
      geomU q ((b+1)/2+1) +
        (jacobiSym (p:ℤ) q : ℝ) * geomU q ((b+1)/2) := by
    rw [hr1]; ring
  have hb2 : geomU p ((a+1)/2+1) -
      (jacobiSym (p:ℤ) q : ℝ) * geomU p ((a+1)/2) =
      geomU p ((a+1)/2+1) +
        (jacobiSym (q:ℤ) p : ℝ) * geomU p ((a+1)/2) := by
    rw [hr2]; ring
  rw [hb1, hb2] at h
  convert h using 1; push_cast; ring

/-- The α=β=1 specialization of the printed inner-minus (7.1).
At p=5 and q=3 all geometric factors equal one. -/
noncomputable def printed71_one_one (p q : ℕ) : ℝ :=
  ((p * q : ℕ) : ℝ) / 2 - 1 / 2 - (hStar q - hStar (p * q))

theorem actual_S_fifteen : (residueSum 15 : ℝ) / 15 = (14 / 3 : ℝ) := by
  rw [residueSum_fifteen]
  norm_num

theorem printed71_five_three : printed71_one_one 5 3 = (26 / 3 : ℝ) := by
  simp [printed71_one_one, hStar_three, hStar_fifteen]
  norm_num

theorem printed71_counterexample :
    printed71_one_one 5 3 ≠ (residueSum 15 : ℝ) / 15 := by
  rw [printed71_five_three, actual_S_fifteen]
  norm_num

/-- The corrected inner-plus identity holds in the same example, and
the formula on both sides uses values derived from closed_formula. -/
theorem corrected71_five_three :
    (residueSum 15 : ℝ) / 15 =
      (15 - 1 : ℝ) / 2 - (hStar 3 + hStar 15) := by
  rw [actual_S_fifteen, hStar_three, hStar_fifteen]
  norm_num

theorem squarePart_one_of_squarefree {n : ℕ} (hs : Squarefree n) :
    squarePart n = 1 := by
  have hu : IsUnit (Nat.floorRoot 2 n) := hs _ (by
    simpa [pow_two] using (Nat.floorRoot_pow_dvd (n := 2) (a := n)))
  simpa [squarePart, Nat.isUnit_iff] using hu

theorem discriminantDivisors_odd (n : ℕ) (hodd : n % 2 = 1) :
    discriminantDivisors n = n.divisors.filter (fun d => d % 4 = 3) := by
  ext d
  simp only [discriminantDivisors, mem_filter]
  constructor
  · rintro ⟨hd, hp, hzero | hthree⟩
    · have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have h4 : 4 ∣ n :=
        (Nat.dvd_of_mod_eq_zero hzero).trans hdvd
      have hn4 : n % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
      omega
    · exact ⟨hd, hthree⟩
  · rintro ⟨hd, hthree⟩
    exact ⟨hd, by omega, Or.inr hthree⟩

/-- Finite corrected-sign identity, including odd prime-power moduli. -/
theorem odd_residue_divisor_sum (n : ℕ) (hodd : n % 2 = 1) :
    (residueSum n : ℝ) / n = ((n : ℝ) - squarePart n) / 2 -
      ∑ d ∈ n.divisors.filter (fun d => d % 4 = 3), hStar d := by
  have hp : 0 < n := by omega
  rw [residueSum_normalized n hp, discriminantDivisors_odd n hodd]

/-- Corrected sign and square-root term of (7.1) for all positive exponents.
This is the uncollected divisor form; the U-polynomials require conductor
classification and Euler-factor evaluation. -/
theorem corrected71_all_exponents_divisor_form (p q a b : ℕ) (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hp4 : p % 4 = 1) (hq4 : q % 4 = 3) :
    (residueSum (p^a*q^b) : ℝ) / (p^a*q^b) =
      (((p^a*q^b : ℕ) : ℝ) - p^(a/2)*q^(b/2)) / 2 -
        ∑ d ∈ (p^a*q^b).divisors.filter (fun d => d % 4 = 3), hStar d := by
  have hp2 : p % 2 = 1 := by omega
  have hq2 : q % 2 = 1 := by omega
  have hpa : Odd (p^a) := (Nat.odd_iff.mpr hp2).pow
  have hqb : Odd (q^b) := (Nat.odd_iff.mpr hq2).pow
  have hodd : (p^a*q^b) % 2 = 1 := by
    exact Nat.odd_iff.mp (hpa.mul hqb)
  have h := odd_residue_divisor_sum (p^a*q^b) hodd
  rw [squarePart_two_prime_powers p q a b hp hq hpq] at h
  simpa only [Nat.cast_mul, Nat.cast_pow] using h

/-- The corrected inner-plus formula before specializing to two primes.
It holds for every odd squarefree modulus. -/
theorem squarefree_odd_residue (n : ℕ) (hs : Squarefree n)
    (hodd : n % 2 = 1) :
    (residueSum n : ℝ) / n = ((n : ℝ) - 1) / 2 -
      ∑ d ∈ n.divisors.filter (fun d => d % 4 = 3), hStar d := by
  have hp : 0 < n := Nat.pos_of_ne_zero hs.ne_zero
  rw [residueSum_normalized n hp, squarePart_one_of_squarefree hs,
    discriminantDivisors_odd n hodd]
  norm_num

/-- Corrected (7.1) when both prime exponents equal one. The explicit
conductor-factor expression for arbitrary exponents is not used here. -/
theorem corrected71_squarefree_product (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp4 : p % 4 = 1) (hq4 : q % 4 = 3) :
    (residueSum (p*q) : ℝ) / (p*q) =
      ((p*q : ℕ) : ℝ) / 2 - 1 / 2 - (hStar q + hStar (p*q)) := by
  have hd : (p*q).divisors.filter (fun d => d % 4 = 3) = {q,p*q} := by
    have hdiv : (p*q).divisors = {1,p,q,p*q} := by
      rw [Nat.divisors_mul, hp.divisors, hq.divisors]
      ext d
      simp only [Finset.mem_mul, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [mul_comm]
      · intro hm
        rcases hm with h1 | hp1 | hq1 | hpq1
        · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, by simp [h1]⟩
        · exact ⟨p, Or.inr rfl, 1, Or.inl rfl, by simp [hp1]⟩
        · exact ⟨1, Or.inl rfl, q, Or.inr rfl, by simp [hq1]⟩
        · exact ⟨p, Or.inr rfl, q, Or.inr rfl, hpq1.symm⟩
    have hpq4 : (p*q)%4 = 3 := by rw [Nat.mul_mod, hp4, hq4]
    rw [hdiv]
    ext d
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hmem, hmod⟩
      rcases hmem with h1 | hp1 | hq1 | hpq1
      · subst d; norm_num at hmod
      · subst d; rw [hp4] at hmod; contradiction
      · exact Or.inl hq1
      · exact Or.inr hpq1
    · intro hmem
      rcases hmem with hq1 | hpq1
      · exact ⟨Or.inr (Or.inr (Or.inl hq1)), hq1 ▸ hq4⟩
      · exact ⟨Or.inr (Or.inr (Or.inr hpq1)), hpq1 ▸ hpq4⟩
  have hs : Squarefree (p*q) := (Nat.squarefree_mul
    ((Nat.coprime_primes hp hq).mpr hpq)).mpr ⟨hp.squarefree, hq.squarefree⟩
  have hp2 : p%2=1 := by omega
  have hq2 : q%2=1 := by omega
  have hodd : (p*q)%2=1 := by rw [Nat.mul_mod, hp2, hq2]
  have h := squarefree_odd_residue (p*q) hs hodd
  rw [hd] at h
  have hqne : q ≠ p*q := by
    intro heq
    have hq0 := hq.pos
    have hp1 := hp.two_le
    nlinarith
  simp [Finset.sum_pair hqne] at h
  convert h using 1; push_cast; ring

/-- Chamberland–Dilcher's centered quarter sum. -/
noncomputable def quarterError (n : ℕ) : ℝ :=
  (firstFloors n (n / 4) : ℝ) - ((n : ℝ) ^ 2 - 1) / 12

theorem classSum_hStar (n : ℕ) :
    classSum n =
      (∑ d ∈ discriminantDivisors n, hStar d) / 2 := by
  simp [classSum, hStar, ← Finset.mul_sum]

/-- Conjecture 7.3 in both cases, for every odd squarefree modulus. -/
theorem conjecture73 (n : ℕ) (hs : Squarefree n) (hodd : n % 2 = 1) :
    quarterError n =
      (if n % 4 = 3 then (1 - (n : ℝ)) / 4 else 0) -
        (∑ d ∈ n.divisors.filter (fun d => d % 4 = 3), hStar d) / 2 := by
  have hp : 0 < n := Nat.pos_of_ne_zero hs.ne_zero
  have h := quarter_class_formula n hp
  have hroot := squarePart_one_of_squarefree hs
  change Nat.floorRoot 2 n = 1 at hroot
  rw [hroot] at h
  have hsum : (∑ d ∈ n.divisors.filter (fun d => d % 4 = 3), hStar d) / 2 =
      classSum n := by
    rw [← discriminantDivisors_odd n hodd]
    exact (classSum_hStar n).symm
  rw [hsum]
  have hmod : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases hmod with h1 | h3
  · simp only [hodd, h1, Nat.cast_one, sub_self, mul_zero,
      zero_div, zero_add] at h ⊢
    simpa [quarterError] using h
  · simp only [hodd, h3, Nat.cast_ofNat] at h ⊢
    norm_num at h
    dsimp [quarterError]
    linarith

/-- The left side of Chamberland–Dilcher's divisor identity (7.3). -/
noncomputable def cdSignal (n : ℕ) : ℝ :=
  (if n % 4 = 3 then (1 - (n : ℝ)) / 2 else 0) - 2 * quarterError n

/-- The term selected by the congruence class on the right side of (7.3). -/
noncomputable def cdClassTerm (n : ℕ) : ℝ :=
  if n % 4 = 3 then hStar n else 0

theorem conjecture73_divisor_form (n : ℕ) (hs : Squarefree n)
    (hodd : n % 2 = 1) :
    (∑ d ∈ n.divisors, cdClassTerm d) = cdSignal n := by
  have h := conjecture73 n hs hodd
  have hsum : (∑ d ∈ n.divisors, cdClassTerm d) =
      ∑ d ∈ n.divisors.filter (fun d => d % 4 = 3), hStar d := by
    simp [cdClassTerm, Finset.sum_filter]
  rw [hsum]
  dsimp [cdSignal]
  split_ifs at h ⊢ <;> linarith

private theorem odd_squarefree_divisor_closed (m n : ℕ) (hm : m ∣ n)
    (hn : Squarefree n ∧ n % 2 = 1) :
    Squarefree m ∧ m % 2 = 1 := by
  exact ⟨hn.1.squarefree_of_dvd hm,
    Nat.odd_iff.mp (Odd.of_dvd_nat (Nat.odd_iff.mpr hn.2) hm)⟩

/-- Conjecture 7.4: Möbius inversion of (7.3), for all odd squarefree n.
The summand uses the divisor quotient n/d, exactly as in the printed conjecture. -/
theorem conjecture74 (n : ℕ) (hs : Squarefree n) (hodd : n % 2 = 1) :
    (∑ d ∈ n.divisors,
      (ArithmeticFunction.moebius (n / d) : ℝ) * cdSignal d) =
        if n % 4 = 3 then hStar n else 0 := by
  have hp : 0 < n := Nat.pos_of_ne_zero hs.ne_zero
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on
    (s := {m : ℕ | Squarefree m ∧ m % 2 = 1})
    (f := cdClassTerm) (g := cdSignal)
    (fun m k hmk hk => odd_squarefree_divisor_closed m k hmk hk)).mp
    (fun k hk hks => conjecture73_divisor_form k hks.1 hks.2) n hp ⟨hs, hodd⟩
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x y =>
    (ArithmeticFunction.moebius x : ℝ) * cdSignal y)] at h
  exact h

end Principia.MathDB.ChamberlandDilcher
