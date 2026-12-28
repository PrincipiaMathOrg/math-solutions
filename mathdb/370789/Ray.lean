import GarciaClass

/-!
# Square dilations of the class-number contribution

We prove monotonicity and classify equality for every positive base and
dilation. We also prove the exact prime-square recurrence, including
the extra mass at two, and its normalized solution for all exponents.
The proof uses the order class-number formula in Sil's Proof.lean
via GarciaClass.lean. See README.md for source revisions and build commands.
-/

open SquareResidue
namespace Principia.MathDB.Problem357173

private theorem mem_classDivisors {n d : ℕ} (hn : 0 < n) :
    d ∈ discriminantDivisors n ↔ d ∣ n ∧ isNegativeDiscriminantAbs d := by
  simp [discriminantDivisors, Nat.mem_divisors, hn.ne']

private theorem classRatio_nonneg (d : ℕ) : 0 ≤ classRatio (-(d : ℤ)) := by
  unfold classRatio
  positivity

private theorem classRatio_pos {d : ℕ} (hd : isNegativeDiscriminantAbs d) :
    0 < classRatio (-(d : ℤ)) := by
  have hdisc := (negativeDiscriminantAbs_iff d).mp hd
  unfold classRatio
  have hclass := orderClassNumber_pos (-(d : ℤ)) hdisc.1 hdisc.2
  have hclass' : (0 : ℝ) < (orderClassNumber (-(d : ℤ)) : ℝ) := by exact_mod_cast hclass
  have hunit : (0 : ℝ) < (orderUnitCount (-(d : ℤ)) : ℝ) := by
    unfold orderUnitCount
    split_ifs <;> norm_num
  exact div_pos hclass' hunit

private theorem classDivisors_mul_square {n d s : ℕ}
    (hn : 0 < n) (hs : 0 < s) (hd : d ∈ discriminantDivisors n) :
    d * s ^ 2 ∈ discriminantDivisors (n * s ^ 2) := by
  have hd' := (mem_classDivisors hn).mp hd
  apply (mem_classDivisors (mul_pos hn (pow_pos hs _))).mpr
  exact ⟨mul_dvd_mul_right hd'.1 _, negativeDiscriminantAbs_square_mul hd'.2 hs⟩

private theorem classDivisors_mul {n d s : ℕ}
    (hn : 0 < n) (hs : 0 < s) (hd : d ∈ discriminantDivisors n) :
    d ∈ discriminantDivisors (n * s) := by
  have hd' := (mem_classDivisors hn).mp hd
  apply (mem_classDivisors (mul_pos hn hs)).mpr
  exact ⟨hd'.1.trans (dvd_mul_right n s), hd'.2⟩

private theorem conductorCorrection_prime (d : ℕ) {p : ℕ} (hp : p.Prime) :
    conductorCorrection d p = (p : ℝ) - fundamentalCharacter d p := by
  unfold conductorCorrection eulerProduct
  rw [hp.primeFactors, Finset.prod_singleton]
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp

private theorem classRatio_square_prime {d p : ℕ}
    (hd : isNegativeDiscriminantAbs d) (hp : p.Prime) :
    classRatio (-((d * p ^ 2 : ℕ) : ℤ)) =
      ((p : ℝ) - fundamentalCharacter d p) * classRatio (-(d : ℤ)) := by
  rw [orderClassNumber_conductor d p hd hp.pos, conductorCorrection_prime d hp]
  ring

private theorem fundamentalCharacter_prime_le_one {d p : ℕ}
    (hd : isNegativeDiscriminantAbs d) (hp : p.Prime) :
    fundamentalCharacter d p ≤ 1 := by
  rcases fundamentalCharacter_prime_values d p hd hp with h | h | h <;> linarith

private theorem fundamentalCharacter_prime_zero_of_dvd {d p : ℕ}
    (hd : isNegativeDiscriminantAbs d) (hp : p.Prime) (hpd : p ∣ d) :
    fundamentalCharacter d p = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply (fundamentalCharacter_prime_eq_zero_iff d p hd).mpr
  have h : (p : ℤ) ∣ (d : ℤ) := by exact_mod_cast hpd
  exact dvd_neg.mpr h

private theorem prime_term_bound {d p : ℕ}
    (hd : isNegativeDiscriminantAbs d) (hp : p.Prime) :
    (p : ℝ) * classRatio (-(d : ℤ)) ≤
      classRatio (-((d * p ^ 2 : ℕ) : ℤ)) +
        if p ∣ d then 0 else classRatio (-(d : ℤ)) := by
  rw [classRatio_square_prime hd hp]
  split_ifs with hpd
  · rw [fundamentalCharacter_prime_zero_of_dvd hd hp hpd]
    simp
  ·
    have hχ := fundamentalCharacter_prime_le_one hd hp
    have hw := classRatio_nonneg d
    have hprod : 0 ≤ (1 - fundamentalCharacter d p) * classRatio (-(d : ℤ)) :=
      mul_nonneg (sub_nonneg.mpr hχ) hw
    nlinarith

private def raisedDivisors (n p : ℕ) : Finset ℕ :=
  (discriminantDivisors n).image (fun d => d * p ^ 2)

private def unramifiedDivisors (n p : ℕ) : Finset ℕ :=
  (discriminantDivisors n).filter (fun d => ¬ p ∣ d)

private theorem raisedDivisors_subset {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    raisedDivisors n p ⊆ discriminantDivisors (n * p ^ 2) := by
  intro d hd
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
  exact classDivisors_mul_square hn hp.pos he

private theorem unramifiedDivisors_subset {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    unramifiedDivisors n p ⊆ discriminantDivisors (n * p ^ 2) := by
  intro d hd
  exact classDivisors_mul hn (pow_pos hp.pos _) (Finset.mem_filter.mp hd).1

private theorem raised_unramified_disjoint (n p : ℕ) :
    Disjoint (raisedDivisors n p) (unramifiedDivisors n p) := by
  apply Finset.disjoint_left.mpr
  intro d hdraise hdold
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hdraise
  have hnot : ¬ p ∣ e * p ^ 2 := (Finset.mem_filter.mp hdold).2
  apply hnot
  exact ⟨e * p, by ring⟩

private theorem raised_injective {p : ℕ} (hp : p.Prime) :
    Function.Injective (fun d : ℕ => d * p ^ 2) := by
  intro a b hab
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hab

private theorem sum_raised (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (∑ d ∈ raisedDivisors n p, classRatio (-(d : ℤ))) =
      ∑ d ∈ discriminantDivisors n,
        classRatio (-((d * p ^ 2 : ℕ) : ℤ)) := by
  unfold raisedDivisors
  rw [Finset.sum_image (fun a _ b _ hab => raised_injective hp hab)]

private theorem sum_unramified (n p : ℕ) :
    (∑ d ∈ unramifiedDivisors n p, classRatio (-(d : ℤ))) =
      ∑ d ∈ discriminantDivisors n,
        if p ∣ d then 0 else classRatio (-(d : ℤ)) := by
  simp [unramifiedDivisors, Finset.sum_filter, ite_not]

private theorem prime_sum_lower (n p : ℕ) (hn : 0 < n) (hp : p.Prime) :
    (p : ℝ) * classSum n ≤
      ∑ d ∈ raisedDivisors n p ∪ unramifiedDivisors n p,
        classRatio (-(d : ℤ)) := by
  calc
    (p : ℝ) * classSum n =
        ∑ d ∈ discriminantDivisors n, (p : ℝ) * classRatio (-(d : ℤ)) := by
      simp [classSum, Finset.mul_sum]
    _ ≤ ∑ d ∈ discriminantDivisors n,
        (classRatio (-((d * p ^ 2 : ℕ) : ℤ)) +
        if p ∣ d then 0 else classRatio (-(d : ℤ))) := by
      apply Finset.sum_le_sum
      intro d hd
      exact prime_term_bound ((mem_classDivisors hn).mp hd).2 hp
    _ = (∑ d ∈ raisedDivisors n p, classRatio (-(d : ℤ))) +
        (∑ d ∈ unramifiedDivisors n p, classRatio (-(d : ℤ))) := by
      rw [Finset.sum_add_distrib]
      rw [sum_raised n hp, sum_unramified]
    _ = ∑ d ∈ raisedDivisors n p ∪ unramifiedDivisors n p,
        classRatio (-(d : ℤ)) :=
      (Finset.sum_union (raised_unramified_disjoint n p)).symm

/-- Prime-square dilation increases the class sum by at least the prime factor. -/
theorem classSum_prime_step (n p : ℕ) (hn : 0 < n) (hp : p.Prime) :
    (p : ℝ) * classSum n ≤ classSum (n * p ^ 2) := by
  let S := discriminantDivisors n
  let A := raisedDivisors n p
  let B := unramifiedDivisors n p
  let T := discriminantDivisors (n * p ^ 2)
  have hAB : A ∪ B ⊆ T := Finset.union_subset
    (raisedDivisors_subset hn hp) (unramifiedDivisors_subset hn hp)
  have hdis : Disjoint A B := raised_unramified_disjoint n p
  have hnonneg : ∀ d ∈ T, d ∉ A ∪ B → 0 ≤ classRatio (-(d : ℤ)) := by
    intro d _ _
    exact classRatio_nonneg d
  exact (prime_sum_lower n p hn hp).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hAB hnonneg)

private theorem classSum_prime_step_strict_of_extra (n p e : ℕ)
    (hn : 0 < n) (hp : p.Prime)
    (he : e ∈ discriminantDivisors (n * p ^ 2))
    (hex : e ∉ raisedDivisors n p ∪ unramifiedDivisors n p) :
    (p : ℝ) * classSum n < classSum (n * p ^ 2) := by
  have hAB : raisedDivisors n p ∪ unramifiedDivisors n p ⊆
      discriminantDivisors (n * p ^ 2) := Finset.union_subset
        (raisedDivisors_subset hn hp) (unramifiedDivisors_subset hn hp)
  have hpos := classRatio_pos ((mem_classDivisors (mul_pos hn (pow_pos hp.pos _))).mp he).2
  have hnonneg : ∀ d ∈ discriminantDivisors (n * p ^ 2),
      d ∉ raisedDivisors n p ∪ unramifiedDivisors n p →
      0 ≤ classRatio (-(d : ℤ)) := by
    intro d _ _
    exact classRatio_nonneg d
  exact lt_of_le_of_lt (prime_sum_lower n p hn hp)
    (Finset.sum_lt_sum_of_subset hAB he hex hpos hnonneg)

/-- Square dilation monotonicity for every positive dilation. -/
theorem classSum_square_mono (n q : ℕ) (hn : 0 < n) (hq : 0 < q) :
    (q : ℝ) * classSum n ≤ classSum (n * q ^ 2) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hq1 : q = 1
    · subst q
      simp
    · obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hq1
      let r := q / p
      have hrpos : 0 < r := Nat.div_pos (Nat.le_of_dvd hq hpq) hp.pos
      have hrlt : r < q := Nat.div_lt_self hq hp.one_lt
      have hqr : q = p * r := (Nat.mul_div_cancel' hpq).symm
      have hih := ih r hrlt hrpos
      have hstep := classSum_prime_step (n * r ^ 2) p
        (mul_pos hn (pow_pos hrpos _)) hp
      have hmul : (p : ℝ) * ((r : ℝ) * classSum n) ≤
          (p : ℝ) * classSum (n * r ^ 2) :=
        mul_le_mul_of_nonneg_left hih (by positivity)
      calc
        (q : ℝ) * classSum n = (p : ℝ) * ((r : ℝ) * classSum n) := by
          rw [hqr]
          push_cast
          ring
        _ ≤ (p : ℝ) * classSum (n * r ^ 2) := hmul
        _ ≤ classSum ((n * r ^ 2) * p ^ 2) := hstep
        _ = classSum (n * q ^ 2) := by
          congr 1
          rw [hqr]
          ring

/-- A new term of discriminant `-4` makes the prime step at two strict. -/
theorem classSum_two_step_strict (n : ℕ) (hn : 0 < n) :
    (2 : ℝ) * classSum n < classSum (n * 2 ^ 2) := by
  have hfour : 4 ∈ discriminantDivisors (n * 2 ^ 2) := by
    apply (mem_classDivisors (mul_pos hn (by norm_num))).mpr
    constructor
    · refine ⟨n, ?_⟩
      ring
    · decide
  have hnot : 4 ∉ raisedDivisors n 2 ∪ unramifiedDivisors n 2 := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp h
      have hdisc := ((mem_classDivisors hn).mp hd).2
      have hdge : 3 ≤ d := by
        rcases hdisc with ⟨hpos, hmod | hmod⟩ <;> omega
      nlinarith
    · exact (Finset.mem_filter.mp h).2 (by norm_num)
  exact classSum_prime_step_strict_of_extra n 2 4 hn (by norm_num) hfour hnot

/-- For primes congruent to three modulo four, `-p` contributes a new term. -/
theorem classSum_three_mod_four_step_strict (n p : ℕ) (hn : 0 < n)
    (hp : p.Prime) (hp3 : p % 4 = 3) :
    (p : ℝ) * classSum n < classSum (n * p ^ 2) := by
  have hpnew : p ∈ discriminantDivisors (n * p ^ 2) := by
    apply (mem_classDivisors (mul_pos hn (pow_pos hp.pos _))).mpr
    constructor
    · refine ⟨n * p, ?_⟩
      ring
    · exact ⟨hp.pos, Or.inr hp3⟩
  have hnot : p ∉ raisedDivisors n p ∪ unramifiedDivisors n p := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp h
      have hdpos := ((mem_classDivisors hn).mp hd).2.1
      have hsq : p < p ^ 2 := by nlinarith [hp.two_le]
      have hle : p ^ 2 ≤ d * p ^ 2 := by
        simpa using (Nat.mul_le_mul_right (p ^ 2) hdpos)
      omega
    · exact (Finset.mem_filter.mp h).2 (dvd_refl p)
  exact classSum_prime_step_strict_of_extra n p p hn hp hpnew hnot

/-- A discriminant divisor coprime to a prime `p ≡ 1 (mod 4)` gives
    an extra discriminant divisor with exactly one new factor of `p`. -/
theorem classSum_one_mod_four_step_strict_of_coprime (n p d : ℕ)
    (hn : 0 < n) (hp : p.Prime) (hp1 : p % 4 = 1)
    (hd : d ∈ discriminantDivisors n) (hpd : ¬ p ∣ d) :
    (p : ℝ) * classSum n < classSum (n * p ^ 2) := by
  have hd' := (mem_classDivisors hn).mp hd
  have hdnew : isNegativeDiscriminantAbs (d * p) := by
    constructor
    · exact mul_pos hd'.2.1 hp.pos
    · rcases hd'.2.2 with h0 | h3
      · left
        simp [Nat.mul_mod, hp1, h0]
      · right
        simp [Nat.mul_mod, hp1, h3]
  have hnew : d * p ∈ discriminantDivisors (n * p ^ 2) := by
    apply (mem_classDivisors (mul_pos hn (pow_pos hp.pos _))).mpr
    constructor
    · obtain ⟨t, ht⟩ := hd'.1
      refine ⟨t * p, ?_⟩
      rw [ht]
      ring
    · exact hdnew
  have hnot : d * p ∉ raisedDivisors n p ∪ unramifiedDivisors n p := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨e, he, heq⟩ := Finset.mem_image.mp h
      have hc : e * p = d := by
        apply Nat.eq_of_mul_eq_mul_right hp.pos
        calc
          (e * p) * p = e * p ^ 2 := by ring
          _ = d * p := heq
      exact hpd ⟨e, by simpa [Nat.mul_comm] using hc.symm⟩
    · exact (Finset.mem_filter.mp h).2 (dvd_mul_left p d)
  exact classSum_prime_step_strict_of_extra n p (d * p) hn hp hnew hnot

/-- A divisor with exactly one factor of `p` itself supplies the extra term. -/
theorem classSum_prime_step_strict_of_single_factor (n p d : ℕ)
    (hn : 0 < n) (hp : p.Prime)
    (hd : d ∈ discriminantDivisors n) (hpd : p ∣ d) (hp2d : ¬ p ^ 2 ∣ d) :
    (p : ℝ) * classSum n < classSum (n * p ^ 2) := by
  have hnew : d ∈ discriminantDivisors (n * p ^ 2) :=
    classDivisors_mul hn (pow_pos hp.pos _) hd
  have hnot : d ∉ raisedDivisors n p ∪ unramifiedDivisors n p := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨e, _, heq⟩ := Finset.mem_image.mp h
      exact hp2d ⟨e, by simpa [Nat.mul_comm] using heq.symm⟩
    · exact (Finset.mem_filter.mp h).2 hpd
  exact classSum_prime_step_strict_of_extra n p d hn hp hnew hnot

private theorem minimal_discriminant_not_square_divisible (n p : ℕ)
    (hn : 0 < n) (hp : p.Prime) (hp1 : p % 4 = 1)
    (hS : (discriminantDivisors n).Nonempty) :
    ¬ p ^ 2 ∣ (discriminantDivisors n).min' hS := by
  let e := (discriminantDivisors n).min' hS
  have he : e ∈ discriminantDivisors n := Finset.min'_mem _ _
  have hed := (mem_classDivisors hn).mp he
  intro hp2e
  obtain ⟨t, ht⟩ := hp2e
  change e = p ^ 2 * t at ht
  have htpos : 0 < t := by
    by_contra h
    have hz : t = 0 := by omega
    rw [hz] at ht
    simp at ht
    have hepos : 0 < e := hed.2.1
    omega
  have hp2gt : 1 < p ^ 2 := by nlinarith [hp.two_le]
  have htlt : t < e := by
    rw [ht]
    nlinarith
  have hp2mod : p ^ 2 % 4 = 1 := by
    rw [pow_two, Nat.mul_mod, hp1]
  have hmod : e % 4 = t % 4 := by
    simp [ht, Nat.mul_mod, hp2mod]
  have htdisc : isNegativeDiscriminantAbs t := by
    refine ⟨htpos, ?_⟩
    rcases hed.2.2 with h0 | h3
    · exact Or.inl (by simpa [hmod] using h0)
    · exact Or.inr (by simpa [hmod] using h3)
  have hte : t ∣ e := ⟨p ^ 2, by rw [ht]; ring⟩
  have htm : t ∈ discriminantDivisors n :=
    (mem_classDivisors hn).mpr ⟨hte.trans hed.1, htdisc⟩
  exact (Nat.not_le_of_gt htlt) (Finset.min'_le (discriminantDivisors n) t htm)

/-- Every nonempty class sum grows strictly under a prime-square dilation. -/
theorem classSum_prime_step_strict_of_nonempty (n p : ℕ)
    (hn : 0 < n) (hp : p.Prime)
    (hS : (discriminantDivisors n).Nonempty) :
    (p : ℝ) * classSum n < classSum (n * p ^ 2) := by
  by_cases hp2 : p = 2
  · simpa [hp2] using (classSum_two_step_strict n hn)
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · exact False.elim (hp2 h2)
    · omega
  rcases hmod with hp1 | hp3
  · let d := (discriminantDivisors n).min' hS
    have hd : d ∈ discriminantDivisors n := Finset.min'_mem _ _
    have hp2d : ¬ p ^ 2 ∣ d := minimal_discriminant_not_square_divisible n p hn hp hp1 hS
    by_cases hpd : p ∣ d
    · exact classSum_prime_step_strict_of_single_factor n p d hn hp hd hpd hp2d
    · exact classSum_one_mod_four_step_strict_of_coprime n p d hn hp hp1 hd hpd
  · exact classSum_three_mod_four_step_strict n p hn hp hp3

/-- A nonempty class sum grows strictly under every nontrivial square dilation. -/
theorem classSum_square_strict_of_nonempty (n q : ℕ)
    (hn : 0 < n) (hq : 1 < q)
    (hS : (discriminantDivisors n).Nonempty) :
    (q : ℝ) * classSum n < classSum (n * q ^ 2) := by
  obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
  let r := q / p
  have hrpos : 0 < r := Nat.div_pos (Nat.le_of_dvd (by omega : 0 < q) hpq) hp.pos
  have hqr : q = p * r := (Nat.mul_div_cancel' hpq).symm
  obtain ⟨d, hd⟩ := hS
  have hS' : (discriminantDivisors (n * r ^ 2)).Nonempty :=
    ⟨d * r ^ 2, classDivisors_mul_square hn hrpos hd⟩
  have hmono := classSum_square_mono n r hn hrpos
  have hstep := classSum_prime_step_strict_of_nonempty (n * r ^ 2) p
    (mul_pos hn (pow_pos hrpos _)) hp hS'
  have hmul : (p : ℝ) * ((r : ℝ) * classSum n) ≤
      (p : ℝ) * classSum (n * r ^ 2) :=
    mul_le_mul_of_nonneg_left hmono (by positivity)
  calc
    (q : ℝ) * classSum n = (p : ℝ) * ((r : ℝ) * classSum n) := by
      rw [hqr]
      push_cast
      ring
    _ ≤ (p : ℝ) * classSum (n * r ^ 2) := hmul
    _ < classSum ((n * r ^ 2) * p ^ 2) := hstep
    _ = classSum (n * q ^ 2) := by
      congr 1
      rw [hqr]
      ring

/-- The stated strictness criterion, including zero class sums. -/
theorem classSum_square_strict_of_positive_target (n q : ℕ)
    (hn : 0 < n) (hq : 1 < q)
    (htarget : 0 < classSum (n * q ^ 2)) :
    (q : ℝ) * classSum n < classSum (n * q ^ 2) := by
  by_cases hS : (discriminantDivisors n).Nonempty
  · exact classSum_square_strict_of_nonempty n q hn hq hS
  · have hempty : discriminantDivisors n = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [classSum, hempty] at *
    exact htarget

/-- Half of the manuscript quantity Z, using the h/w convention. -/
noncomputable def normalizedClassSum (n : ℕ) : ℝ :=
  Real.pi * classSum n / Real.sqrt (n : ℝ)

private theorem sqrt_nat_mul_square (n q : ℕ) (hn : 0 < n) :
    Real.sqrt ((n * q ^ 2 : ℕ) : ℝ) = Real.sqrt (n : ℝ) * (q : ℝ) := by
  have hnR : 0 ≤ (n : ℝ) := by positivity
  have hqR : 0 ≤ (q : ℝ) := by positivity
  have hleft : 0 ≤ Real.sqrt ((n * q ^ 2 : ℕ) : ℝ) := Real.sqrt_nonneg _
  have hright : 0 ≤ Real.sqrt (n : ℝ) * (q : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) hqR
  have hsq : (Real.sqrt ((n * q ^ 2 : ℕ) : ℝ)) ^ 2 =
      (Real.sqrt (n : ℝ) * (q : ℝ)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hnR]
    push_cast
    ring
  nlinarith

/-- Monotonicity in the normalization Z/2. -/
theorem normalizedClassSum_square_mono (n q : ℕ) (hn : 0 < n) (hq : 0 < q) :
    normalizedClassSum n ≤ normalizedClassSum (n * q ^ 2) := by
  have hbase : 0 < Real.sqrt (n : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hscaled := mul_le_mul_of_nonneg_left (classSum_square_mono n q hn hq)
    (mul_nonneg Real.pi_pos.le hbase.le)
  rw [normalizedClassSum, normalizedClassSum, sqrt_nat_mul_square n q hn]
  apply (div_le_div_iff₀ hbase (mul_pos hbase hqR)).mpr
  nlinarith [hscaled]

theorem normalizedClassSum_square_strict_of_positive_target (n q : ℕ)
    (hn : 0 < n) (hq : 1 < q)
    (htarget : 0 < classSum (n * q ^ 2)) :
    normalizedClassSum n < normalizedClassSum (n * q ^ 2) := by
  have hbase : 0 < Real.sqrt (n : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hqR : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hscaled := mul_lt_mul_of_pos_left
    (classSum_square_strict_of_positive_target n q hn hq htarget)
    (mul_pos Real.pi_pos hbase)
  rw [normalizedClassSum, normalizedClassSum, sqrt_nat_mul_square n q hn]
  apply (div_lt_div_iff₀ hbase (mul_pos hbase hqR)).mpr
  nlinarith [hscaled]

/-- Equality is possible only for the trivial dilation or a vanishing target. -/
theorem classSum_square_eq_iff (n q : ℕ) (hn : 0 < n) (hq : 0 < q) :
    (q : ℝ) * classSum n = classSum (n * q ^ 2) ↔
      q = 1 ∨ classSum (n * q ^ 2) = 0 := by
  constructor
  · intro he
    by_cases h : q = 1
    · exact Or.inl h
    right
    apply le_antisymm _ (classSum_nonneg _)
    exact le_of_not_gt (fun ht =>
      (ne_of_lt (classSum_square_strict_of_positive_target n q hn (by omega) ht)) he)
  · rintro (rfl | hz)
    · simp
    apply le_antisymm (classSum_square_mono n q hn hq)
    rw [hz]
    exact mul_nonneg (by positivity) (classSum_nonneg _)

/-- The same equality cases after dividing out the square-root growth. -/
theorem normalizedClassSum_square_eq_iff (n q : ℕ) (hn : 0 < n) (hq : 0 < q) :
    normalizedClassSum n = normalizedClassSum (n * q ^ 2) ↔
      q = 1 ∨ classSum (n * q ^ 2) = 0 := by
  constructor
  · intro he
    by_cases h : q = 1
    · exact Or.inl h
    right
    apply le_antisymm _ (classSum_nonneg _)
    exact le_of_not_gt (fun ht =>
      (ne_of_lt (normalizedClassSum_square_strict_of_positive_target n q hn
        (by omega) ht)) he)
  · rintro (rfl | hz)
    · simp
    apply le_antisymm (normalizedClassSum_square_mono n q hn hq)
    rw [normalizedClassSum, normalizedClassSum, hz, mul_zero, zero_div]
    exact div_nonneg (mul_nonneg Real.pi_pos.le (classSum_nonneg _)) (Real.sqrt_nonneg _)

private theorem grid_mem_divisors {n d : ℕ} (hn : 0 < n) :
    d ∈ discriminantDivisors n ↔ d ∣ n ∧ isNegativeDiscriminantAbs d := by
  simp [discriminantDivisors, Nat.mem_divisors, hn.ne']

private def freshDivisors (n p : ℕ) : Finset ℕ :=
  discriminantDivisors (n * p ^ 2) \ discriminantDivisors n

private theorem grid_base_subset {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    discriminantDivisors n ⊆ discriminantDivisors (n * p ^ 2) := by
  intro d hd
  have h := (grid_mem_divisors hn).mp hd
  apply (grid_mem_divisors (mul_pos hn (pow_pos hp.pos _))).mpr
  exact ⟨h.1.trans (dvd_mul_right n _), h.2⟩

private theorem grid_sum_fresh (n p : ℕ) (hn : 0 < n) (hp : p.Prime) :
    classSum (n * p ^ 2) = classSum n +
      ∑ d ∈ freshDivisors n p, classRatio (-(d : ℤ)) := by
  unfold classSum freshDivisors
  have h := Finset.sum_sdiff (s₁ := discriminantDivisors n)
    (s₂ := discriminantDivisors (n * p ^ 2))
    (f := fun d : ℕ => classRatio (-(d : ℤ))) (grid_base_subset hn hp)
  simpa only [add_comm] using h.symm

private theorem fresh_ramified (n p d : ℕ) (hn : 0 < n) (hp : p.Prime)
    (hd : d ∈ freshDivisors n p) : p ∣ d := by
  have hnew := (grid_mem_divisors (mul_pos hn (pow_pos hp.pos _))).mp
    (Finset.mem_sdiff.mp hd).1
  have hold : d ∉ discriminantDivisors n := (Finset.mem_sdiff.mp hd).2
  by_contra hpd
  have hcop : d.Coprime (p ^ 2) :=
    ((hp.coprime_iff_not_dvd.mpr hpd).symm).pow_right _
  have hdiv : d ∣ n := (hcop.dvd_mul_right).mp hnew.1
  exact hold ((grid_mem_divisors hn).mpr ⟨hdiv, hnew.2⟩)

private theorem grid_conductor_prime (d : ℕ) {p : ℕ} (hp : p.Prime) :
    conductorCorrection d p = (p : ℝ) - fundamentalCharacter d p := by
  unfold conductorCorrection eulerProduct
  rw [hp.primeFactors, Finset.prod_singleton]
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp

private theorem grid_classRatio_ramified {d p : ℕ}
    (hd : isNegativeDiscriminantAbs d) (hp : p.Prime) (hpd : p ∣ d) :
    classRatio (-((d * p ^ 2 : ℕ) : ℤ)) =
      (p : ℝ) * classRatio (-(d : ℤ)) := by
  have hzero : fundamentalCharacter d p = 0 := by
    let _ : Fact p.Prime := ⟨hp⟩
    apply (fundamentalCharacter_prime_eq_zero_iff d p hd).mpr
    have h : (p : ℤ) ∣ (d : ℤ) := by exact_mod_cast hpd
    exact dvd_neg.mpr h
  rw [orderClassNumber_conductor d p hd hp.pos, grid_conductor_prime d hp, hzero]
  ring

private def raisedFresh (n p : ℕ) : Finset ℕ :=
  (freshDivisors n p).image (fun d => d * p ^ 2)

private theorem raisedFresh_subset (n p : ℕ) (hn : 0 < n) (hp : p.Prime) :
    raisedFresh n p ⊆ freshDivisors (n * p ^ 2) p := by
  intro e he
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
  have hd' := (Finset.mem_sdiff.mp hd).1
  have hd'' := (grid_mem_divisors (mul_pos hn (pow_pos hp.pos _))).mp hd'
  apply Finset.mem_sdiff.mpr
  constructor
  · apply (grid_mem_divisors
      (mul_pos (mul_pos hn (pow_pos hp.pos _)) (pow_pos hp.pos _))).mpr
    exact ⟨mul_dvd_mul_right hd''.1 _, negativeDiscriminantAbs_square_mul hd''.2 hp.pos⟩
  · intro hold
    have hdiv := ((grid_mem_divisors (mul_pos hn (pow_pos hp.pos _))).mp hold).1
    have hdiv' : d ∣ n := by
      exact (Nat.mul_dvd_mul_iff_right (pow_pos hp.pos _)).mp hdiv
    have hbase : d ∈ discriminantDivisors n :=
      (grid_mem_divisors hn).mpr ⟨hdiv', hd''.2⟩
    exact (Finset.mem_sdiff.mp hd).2 hbase

private theorem raisedFresh_sum (n p : ℕ) (hn : 0 < n) (hp : p.Prime) :
    (∑ d ∈ raisedFresh n p, classRatio (-(d : ℤ))) =
      (p : ℝ) * (∑ d ∈ freshDivisors n p, classRatio (-(d : ℤ))) := by
  have hinj : Function.Injective (fun d : ℕ => d * p ^ 2) := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hab
  unfold raisedFresh
  rw [Finset.sum_image (fun a _ b _ hab => hinj hab), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdisc := ((grid_mem_divisors (mul_pos hn (pow_pos hp.pos _))).mp
    (Finset.mem_sdiff.mp hd).1).2
  exact grid_classRatio_ramified hdisc hp (fresh_ramified n p d hn hp hd)

private theorem grid_fresh_dvd_square (n p d : ℕ) (hp : p.Prime)
    (hdiv : d ∣ n * p ^ 4) (hnot : ¬ d ∣ n * p ^ 2) : p ^ 2 ∣ d := by
  have hpd : p ∣ d := by
    by_contra h
    have hcop : d.Coprime (p ^ 4) :=
      ((hp.coprime_iff_not_dvd.mpr h).symm).pow_right _
    have hdn : d ∣ n := (hcop.dvd_mul_right).mp hdiv
    exact hnot (hdn.trans (dvd_mul_right n _))
  obtain ⟨t, ht⟩ := hpd
  by_contra hp2
  have hpt : ¬ p ∣ t := by
    intro h
    obtain ⟨u, hu⟩ := h
    apply hp2
    refine ⟨u, ?_⟩
    rw [ht, hu]
    ring
  have htdiv : t ∣ n * p ^ 3 := by
    have h : p * t ∣ p * (n * p ^ 3) := by
      simpa [ht, pow_succ, mul_assoc, mul_comm, mul_left_comm] using hdiv
    exact (Nat.mul_dvd_mul_iff_left hp.pos).mp h
  have hcop : t.Coprime (p ^ 3) :=
    ((hp.coprime_iff_not_dvd.mpr hpt).symm).pow_right _
  have htn : t ∣ n := (hcop.dvd_mul_right).mp htdiv
  obtain ⟨u, hu⟩ := htn
  apply hnot
  refine ⟨u * p, ?_⟩
  rw [ht, hu]
  ring

private theorem grid_fresh_preimage (n p d : ℕ) (hn : 0 < n) (hp : p.Prime)
    (hd : d ∈ freshDivisors (n * p ^ 2) p) :
    ∃ e : ℕ, d = e * p ^ 2 ∧ e ∣ n * p ^ 2 ∧ ¬ e ∣ n := by
  have hpos1 : 0 < n * p ^ 2 := mul_pos hn (pow_pos hp.pos _)
  have hpos2 : 0 < (n * p ^ 2) * p ^ 2 := mul_pos hpos1 (pow_pos hp.pos _)
  have hnew := (Finset.mem_sdiff.mp hd).1
  have hnot := (Finset.mem_sdiff.mp hd).2
  have hdiv := ((grid_mem_divisors hpos2).mp hnew).1
  have hnotdiv : ¬ d ∣ n * p ^ 2 := by
    intro h
    exact hnot ((grid_mem_divisors hpos1).mpr
      ⟨h, ((grid_mem_divisors hpos2).mp hnew).2⟩)
  have hdiv4 : d ∣ n * p ^ 4 := by
    simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hdiv
  obtain ⟨e, he⟩ := grid_fresh_dvd_square n p d hp hdiv4 hnotdiv
  have he' : d = e * p ^ 2 := by simpa [mul_comm] using he
  refine ⟨e, he', ?_, ?_⟩
  · have hdiv' : e * p ^ 2 ∣ (n * p ^ 2) * p ^ 2 := by
      simpa [he'] using hdiv
    exact (Nat.mul_dvd_mul_iff_right (pow_pos hp.pos _)).mp hdiv'
  · intro hend
    have hdold : d ∣ n * p ^ 2 := by
      rw [he']
      exact mul_dvd_mul_right hend _
    exact hnotdiv hdold

private theorem grid_odd_prime_square_mod_four {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p ^ 2 % 4 = 1 := by
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · exact False.elim (hp2 h2)
    · omega
  rcases hmod with h | h
  · rw [pow_two, Nat.mul_mod, h]
  · rw [pow_two, Nat.mul_mod, h]

private theorem grid_odd_prime_fresh_eq (n p : ℕ)
    (hn : 0 < n) (hp : p.Prime) (hp2 : p ≠ 2) :
    freshDivisors (n * p ^ 2) p = raisedFresh n p := by
  apply Finset.Subset.antisymm
  · intro d hd
    obtain ⟨e, heq, hend, hnot⟩ := grid_fresh_preimage n p d hn hp hd
    have hdisc := ((grid_mem_divisors
      (mul_pos (mul_pos hn (pow_pos hp.pos _)) (pow_pos hp.pos _))).mp
        (Finset.mem_sdiff.mp hd).1).2
    have hepos : 0 < e := by
      have hdpos : 0 < d := hdisc.1
      by_contra h
      have hz : e = 0 := by omega
      rw [hz] at heq
      simp at heq
      omega
    have hpmod := grid_odd_prime_square_mod_four hp hp2
    have hemod : e % 4 = d % 4 := by
      rw [heq, Nat.mul_mod, hpmod]
      simp
    have hedisc : isNegativeDiscriminantAbs e := by
      refine ⟨hepos, ?_⟩
      rcases hdisc.2 with h0 | h3
      · exact Or.inl (by rw [hemod, h0])
      · exact Or.inr (by rw [hemod, h3])
    have hefresh : e ∈ freshDivisors n p := Finset.mem_sdiff.mpr
      ⟨(grid_mem_divisors (mul_pos hn (pow_pos hp.pos _))).mpr ⟨hend, hedisc⟩,
        fun hbase => hnot ((grid_mem_divisors hn).mp hbase).1⟩
    exact Finset.mem_image.mpr ⟨e, hefresh, heq.symm⟩
  · exact raisedFresh_subset n p hn hp

/-- The recurrence has no correction for odd primes. -/
theorem classSum_odd_prime_grid (n p : ℕ)
    (hn : 0 < n) (hp : p.Prime) (hp2 : p ≠ 2) :
    classSum (n * p ^ 4) + (p : ℝ) * classSum n =
      ((p : ℝ) + 1) * classSum (n * p ^ 2) := by
  let T := ∑ d ∈ freshDivisors n p, classRatio (-(d : ℤ))
  have h1 : classSum (n * p ^ 2) = classSum n + T :=
    grid_sum_fresh n p hn hp
  have h2 : classSum (n * p ^ 4) = classSum (n * p ^ 2) + (p : ℝ) * T := by
    have h := grid_sum_fresh (n * p ^ 2) p (mul_pos hn (pow_pos hp.pos _)) hp
    rw [grid_odd_prime_fresh_eq n p hn hp hp2, raisedFresh_sum n p hn hp] at h
    simpa only [show (n * p ^ 2) * p ^ 2 = n * p ^ 4 by ring] using h
  rw [h2, h1]
  ring

private theorem grid_invalid_preimage (n e : ℕ)
    (hepos : 0 < e) (hediv : e ∣ 4 * n) (henot : ¬ e ∣ n)
    (heinvalid : ¬ isNegativeDiscriminantAbs e) :
    ∃ u : ℕ, e = 2 * u ∧ u ∣ n ∧ ¬ 2 ∣ n := by
  have hnot0 : e % 4 ≠ 0 := by
    intro h
    exact heinvalid ⟨hepos, Or.inl h⟩
  have hnot3 : e % 4 ≠ 3 := by
    intro h
    exact heinvalid ⟨hepos, Or.inr h⟩
  have hmod : e % 4 = 1 ∨ e % 4 = 2 := by
    have hrange := Nat.mod_lt e (by norm_num : 0 < 4)
    omega
  rcases hmod with h1 | h2
  · have hnot2 : ¬ 2 ∣ e := by
      intro hd
      have hz : e % 2 = 0 := Nat.mod_eq_zero_of_dvd hd
      omega
    have hcop : e.Coprime (2 ^ 2) :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).symm).pow_right _
    have hediv' : e ∣ n * 2 ^ 2 := by simpa [pow_two, mul_comm] using hediv
    exact False.elim (henot ((hcop.dvd_mul_right).mp hediv'))
  · let u := 1 + 2 * (e / 4)
    have heq : e = 2 * u := by
      have hdiv := Nat.mod_add_div e 4
      dsimp [u]
      omega
    have huodd : ¬ 2 ∣ u := by
      dsimp [u]
      omega
    have hcop : u.Coprime 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr huodd).symm
    have hediv' : 2 * u ∣ (2 * n) * 2 := by
      simpa [heq, mul_assoc, mul_comm, mul_left_comm] using hediv
    have hu2n : u ∣ 2 * n := by
      have h := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp
        (by simpa [mul_assoc, mul_comm] using hediv' : 2 * u ∣ 2 * (2 * n))
      exact h
    have hun : u ∣ n := (hcop.dvd_mul_right).mp (by simpa [mul_comm] using hu2n)
    have hnodd : ¬ 2 ∣ n := by
      intro h2n
      obtain ⟨v, hv⟩ := h2n
      have huv : u ∣ v := (hcop.dvd_mul_right).mp
        (by simpa [hv, mul_comm] using hun)
      obtain ⟨w, hw⟩ := huv
      apply henot
      refine ⟨w, ?_⟩
      rw [heq, hv, hw]
      ring
    exact ⟨u, heq, hun, hnodd⟩

private theorem grid_valid_preimage_raised (n p d e : ℕ)
    (hn : 0 < n) (hp : p.Prime)
    (heq : d = e * p ^ 2) (hend : e ∣ n * p ^ 2)
    (hnot : ¬ e ∣ n) (hedisc : isNegativeDiscriminantAbs e) :
    d ∈ raisedFresh n p := by
  have hefresh : e ∈ freshDivisors n p := Finset.mem_sdiff.mpr
    ⟨(grid_mem_divisors (mul_pos hn (pow_pos hp.pos _))).mpr ⟨hend, hedisc⟩,
      fun hbase => hnot ((grid_mem_divisors hn).mp hbase).1⟩
  exact Finset.mem_image.mpr ⟨e, hefresh, heq.symm⟩

private def exceptionalDivisors (n : ℕ) : Finset ℕ :=
  (Nat.divisors n).image (fun u => 8 * u)

private theorem grid_two_missed (n d : ℕ) (hn : 0 < n)
    (hd : d ∈ freshDivisors (n * 2 ^ 2) 2)
    (hraised : d ∉ raisedFresh n 2) :
    d ∈ exceptionalDivisors n ∧ ¬ 2 ∣ n := by
  obtain ⟨e, heq, hend, hnot⟩ := grid_fresh_preimage n 2 d hn (by norm_num) hd
  have hepos : 0 < e := by
    have hdisc := ((grid_mem_divisors
      (mul_pos (mul_pos hn (by norm_num)) (by norm_num))).mp
        (Finset.mem_sdiff.mp hd).1).2
    have hdpos : 0 < d := hdisc.1
    by_contra h
    have hz : e = 0 := by omega
    rw [hz] at heq
    simp at heq
    omega
  have heinvalid : ¬ isNegativeDiscriminantAbs e := by
    intro hedisc
    exact hraised (grid_valid_preimage_raised n 2 d e hn (by norm_num)
      heq hend hnot hedisc)
  have hediv : e ∣ 4 * n := by simpa [mul_comm] using hend
  obtain ⟨u, heu, hu, hnodd⟩ := grid_invalid_preimage n e hepos hediv hnot heinvalid
  constructor
  · apply Finset.mem_image.mpr
    refine ⟨u, Nat.mem_divisors.mpr ⟨hu, hn.ne'⟩, ?_⟩
    rw [heq, heu]
    ring
  · exact hnodd

private theorem grid_two_fresh_cover (n : ℕ) (hn : 0 < n) :
    freshDivisors (n * 2 ^ 2) 2 ⊆
      raisedFresh n 2 ∪ exceptionalDivisors n := by
  intro d hd
  by_cases hraised : d ∈ raisedFresh n 2
  · exact Finset.mem_union.mpr (Or.inl hraised)
  · exact Finset.mem_union.mpr (Or.inr (grid_two_missed n d hn hd hraised).1)

private theorem grid_two_exception_subset (n : ℕ) (hn : 0 < n) (hnodd : ¬ 2 ∣ n) :
    exceptionalDivisors n ⊆ freshDivisors (n * 2 ^ 2) 2 := by
  intro d hd
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hd
  have hu' : u ∣ n := (Nat.mem_divisors.mp hu).1
  have hupos : 0 < u := Nat.pos_of_dvd_of_pos hu' hn
  obtain ⟨t, ht⟩ := hu'
  apply Finset.mem_sdiff.mpr
  constructor
  · apply (grid_mem_divisors (mul_pos (mul_pos hn (by norm_num)) (by norm_num))).mpr
    constructor
    · refine ⟨2 * t, ?_⟩
      rw [ht]
      ring
    · constructor
      · omega
      · left
        omega
  · intro hold
    have hdiv := ((grid_mem_divisors (mul_pos hn (by norm_num))).mp hold).1
    have h4div : 4 * (2 * u) ∣ 4 * n := by
      simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using hdiv
    have h2udiv : 2 * u ∣ n :=
      (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 4)).mp h4div
    have h2n : 2 ∣ n := (dvd_mul_right 2 u).trans h2udiv
    exact hnodd h2n

private theorem grid_two_exception_disjoint (n : ℕ) (hn : 0 < n)
    (hnodd : ¬ 2 ∣ n) :
    Disjoint (raisedFresh n 2) (exceptionalDivisors n) := by
  apply Finset.disjoint_left.mpr
  intro d hr he
  obtain ⟨e, hefresh, heq⟩ := Finset.mem_image.mp hr
  obtain ⟨u, hu, hueq⟩ := Finset.mem_image.mp he
  have hu' : u ∣ n := (Nat.mem_divisors.mp hu).1
  have huodd : ¬ 2 ∣ u := by
    intro h
    exact hnodd (h.trans hu')
  have hmodu : u % 4 = 1 ∨ u % 4 = 3 := by
    have hm : u % 2 = 1 := by omega
    omega
  have h2umod : (2 * u) % 4 = 2 := by
    rcases hmodu with h | h
    · rw [Nat.mul_mod, h]
    · rw [Nat.mul_mod, h]
  have he2u : e = 2 * u := by
    apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2 ^ 2)
    calc
      e * 2 ^ 2 = d := heq
      _ = 8 * u := hueq.symm
      _ = (2 * u) * 2 ^ 2 := by ring
  have hedisc := ((grid_mem_divisors (mul_pos hn (by norm_num))).mp
    (Finset.mem_sdiff.mp hefresh).1).2
  rw [he2u] at hedisc
  rcases hedisc.2 with h0 | h3 <;> omega

private theorem grid_two_even_fresh_eq (n : ℕ) (hn : 0 < n) (hneven : 2 ∣ n) :
    freshDivisors (n * 2 ^ 2) 2 = raisedFresh n 2 := by
  apply Finset.Subset.antisymm
  · intro d hd
    by_contra h
    exact (grid_two_missed n d hn hd h).2 hneven
  · exact raisedFresh_subset n 2 hn (by norm_num)

private theorem grid_two_odd_fresh_eq (n : ℕ) (hn : 0 < n) (hnodd : ¬ 2 ∣ n) :
    freshDivisors (n * 2 ^ 2) 2 =
      raisedFresh n 2 ∪ exceptionalDivisors n := by
  apply Finset.Subset.antisymm
  · exact grid_two_fresh_cover n hn
  · exact Finset.union_subset
      (raisedFresh_subset n 2 hn (by norm_num))
      (grid_two_exception_subset n hn hnodd)

private theorem grid_exception_sum (n : ℕ) :
    (∑ d ∈ exceptionalDivisors n, classRatio (-(d : ℤ))) =
      ∑ u ∈ Nat.divisors n, classRatio (-((8 * u : ℕ) : ℤ)) := by
  have hinj : Function.Injective (fun u : ℕ => 8 * u) := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 8) hab
  unfold exceptionalDivisors
  rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]

theorem classSum_two_even_grid (n : ℕ) (hn : 0 < n) (hneven : 2 ∣ n) :
    classSum (n * 2 ^ 4) + (2 : ℝ) * classSum n =
      ((2 : ℝ) + 1) * classSum (n * 2 ^ 2) := by
  let T := ∑ d ∈ freshDivisors n 2, classRatio (-(d : ℤ))
  have h1 : classSum (n * 2 ^ 2) = classSum n + T :=
    grid_sum_fresh n 2 hn (by norm_num)
  have h2 : classSum (n * 2 ^ 4) = classSum (n * 2 ^ 2) + (2 : ℝ) * T := by
    have h := grid_sum_fresh (n * 2 ^ 2) 2 (mul_pos hn (by norm_num)) (by norm_num)
    rw [grid_two_even_fresh_eq n hn hneven,
        raisedFresh_sum n 2 hn (by norm_num)] at h
    change classSum ((n * 2 ^ 2) * 2 ^ 2) =
      classSum (n * 2 ^ 2) + (2 : ℝ) * T at h
    simpa only [show (n * 2 ^ 2) * 2 ^ 2 = n * 2 ^ 4 by ring] using h
  rw [h2, h1]
  ring

theorem classSum_two_odd_grid (n : ℕ) (hn : 0 < n) (hnodd : ¬ 2 ∣ n) :
    classSum (n * 2 ^ 4) + (2 : ℝ) * classSum n =
      ((2 : ℝ) + 1) * classSum (n * 2 ^ 2) +
        (∑ u ∈ Nat.divisors n, classRatio (-((8 * u : ℕ) : ℤ))) := by
  let T := ∑ d ∈ freshDivisors n 2, classRatio (-(d : ℤ))
  let E := ∑ u ∈ Nat.divisors n, classRatio (-((8 * u : ℕ) : ℤ))
  have h1 : classSum (n * 2 ^ 2) = classSum n + T :=
    grid_sum_fresh n 2 hn (by norm_num)
  have h2 : classSum (n * 2 ^ 4) = classSum (n * 2 ^ 2) + (2 : ℝ) * T + E := by
    have h := grid_sum_fresh (n * 2 ^ 2) 2 (mul_pos hn (by norm_num)) (by norm_num)
    rw [grid_two_odd_fresh_eq n hn hnodd,
        Finset.sum_union (grid_two_exception_disjoint n hn hnodd),
        raisedFresh_sum n 2 hn (by norm_num), grid_exception_sum] at h
    change classSum ((n * 2 ^ 2) * 2 ^ 2) =
      classSum (n * 2 ^ 2) + ((2 : ℝ) * T + E) at h
    simpa only [show (n * 2 ^ 2) * 2 ^ 2 = n * 2 ^ 4 by ring, add_assoc] using h
  rw [h2, h1]
  ring

/-- Prime-square grid recurrence, with its sole correction at two. -/
theorem classSum_prime_grid (n p : ℕ) (hn : 0 < n) (hp : p.Prime) :
    classSum (n * p ^ 4) + (p : ℝ) * classSum n =
      ((p : ℝ) + 1) * classSum (n * p ^ 2) +
        if p = 2 ∧ ¬ 2 ∣ n then
          (∑ u ∈ Nat.divisors n, classRatio (-((8 * u : ℕ) : ℤ)))
        else 0 := by
  by_cases hp2 : p = 2
  · subst p
    by_cases hneven : 2 ∣ n
    · simpa [hneven] using (classSum_two_even_grid n hn hneven)
    · simpa [hneven] using (classSum_two_odd_grid n hn hneven)
  · simpa [hp2] using (classSum_odd_prime_grid n p hn hp hp2)

/-- Half of the exceptional mass J in the prime-square recurrence. -/
noncomputable def gridCorrection (N p : ℕ) : ℝ :=
  if p = 2 ∧ ¬ 2 ∣ N then
    ∑ d ∈ Nat.divisors N, classRatio (-((8 * d : ℕ) : ℤ))
  else 0

/-- Values of Z/2 on the prime-square grid. -/
noncomputable def gridZ (n p a : ℕ) : ℝ :=
  normalizedClassSum (n * p ^ (2 * a))

private theorem grid_sqrt (n p a : ℕ) (hn : 0 < n) :
    Real.sqrt ((n * p ^ (2 * a) : ℕ) : ℝ) =
      Real.sqrt (n : ℝ) * (p : ℝ) ^ a := by
  have hnR : 0 ≤ (n : ℝ) := by positivity
  have hleft : 0 ≤ Real.sqrt ((n * p ^ (2 * a) : ℕ) : ℝ) := Real.sqrt_nonneg _
  have hright : 0 ≤ Real.sqrt (n : ℝ) * (p : ℝ) ^ a :=
    mul_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hsq : (Real.sqrt ((n * p ^ (2 * a) : ℕ) : ℝ)) ^ 2 =
      (Real.sqrt (n : ℝ) * (p : ℝ) ^ a) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hnR]
    push_cast
    ring
  nlinarith

theorem gridZ_eq (n p a : ℕ) (hn : 0 < n) :
    gridZ n p a =
      Real.pi * classSum (n * p ^ (2 * a)) /
        (Real.sqrt (n : ℝ) * (p : ℝ) ^ a) := by
  unfold gridZ normalizedClassSum
  rw [grid_sqrt n p a hn]

private theorem grid_pow_step_one (n p a : ℕ) :
    (n * p ^ (2 * a)) * p ^ 2 = n * p ^ (2 * (a + 1)) := by
  rw [show 2 * (a + 1) = 2 * a + 2 by omega, pow_add]
  ring

private theorem grid_pow_step_two (n p a : ℕ) :
    (n * p ^ (2 * a)) * p ^ 4 = n * p ^ (2 * (a + 2)) := by
  rw [show 2 * (a + 2) = 2 * a + 4 by omega, pow_add]
  ring

/-- The recurrence of Lemma 5 with both sides divided by two. -/
theorem gridZ_recurrence (n p a : ℕ) (hn : 0 < n) (hp : p.Prime) :
    gridZ n p (a + 2) - (1 + (p : ℝ)⁻¹) * gridZ n p (a + 1) +
      (p : ℝ)⁻¹ * gridZ n p a =
    Real.pi * gridCorrection (n * p ^ (2 * a)) p /
      ((p : ℝ) ^ (a + 2) * Real.sqrt (n : ℝ)) := by
  let N := n * p ^ (2 * a)
  have hN : 0 < N := mul_pos hn (pow_pos hp.pos _)
  have hgrid := classSum_prime_grid N p hN hp
  change classSum (N * p ^ 4) + (p : ℝ) * classSum N =
    ((p : ℝ) + 1) * classSum (N * p ^ 2) + gridCorrection N p at hgrid
  rw [grid_pow_step_one n p a, grid_pow_step_two n p a] at hgrid
  rw [gridZ_eq n p (a + 2) hn, gridZ_eq n p (a + 1) hn,
      gridZ_eq n p a hn]
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast hn))
  dsimp [N] at hgrid
  field_simp [hpR, hsqrt]
  have hpows : (p : ℝ) * (p : ℝ) ^ (a + 1) = (p : ℝ) ^ (a + 2) := by
    rw [show a + 2 = (a + 1) + 1 by omega, pow_succ]
    ring
  have hpow1 : (p : ℝ) ^ (a + 1) = (p : ℝ) ^ a * (p : ℝ) := by
    rw [pow_succ]
  have hmul := congrArg
    (fun x : ℝ => x * ((p : ℝ) ^ (a + 2) * (p : ℝ) ^ a)) hgrid
  simp only [← hpows, hpow1] at hmul ⊢
  nlinarith [hmul]

/-- The geometric sum `U_p(a)=1+p⁻¹+⋯+p^{-(a-1)}`. -/
noncomputable def gridU (p a : ℕ) : ℝ :=
  ∑ j ∈ Finset.range a, ((p : ℝ)⁻¹) ^ j

theorem gridU_zero (p : ℕ) : gridU p 0 = 0 := by simp [gridU]

theorem gridU_succ (p a : ℕ) :
    gridU p (a + 1) = gridU p a + ((p : ℝ)⁻¹) ^ a := by
  simp [gridU, Finset.sum_range_succ]

private theorem gridU_second (p a : ℕ) :
    gridU p (a + 2) - (1 + (p : ℝ)⁻¹) * gridU p (a + 1) +
      (p : ℝ)⁻¹ * gridU p a = 0 := by
  have h1 := gridU_succ p a
  have h2 := gridU_succ p (a + 1)
  have ha2 : a + 2 = (a + 1) + 1 := by omega
  rw [ha2, h2, h1, pow_succ]
  ring

private theorem gridCorrection_succ_zero (n p a : ℕ) :
    gridCorrection (n * p ^ (2 * (a + 1))) p = 0 := by
  unfold gridCorrection
  by_cases hp2 : p = 2
  · subst p
    have hpow : 2 ∣ 2 ^ (2 * (a + 1)) :=
      dvd_pow_self 2 (by omega : 2 * (a + 1) ≠ 0)
    have hdiv : 2 ∣ n * 2 ^ (2 * (a + 1)) := by
      obtain ⟨t, ht⟩ := hpow
      refine ⟨n * t, ?_⟩
      rw [ht]
      ring
    simp [hdiv]
  · simp [hp2]

/-- The initial correction for Z/2 at `a=0`. -/
noncomputable def gridKick (n p : ℕ) : ℝ :=
  Real.pi * gridCorrection n p /
    ((p : ℝ) ^ 2 * Real.sqrt (n : ℝ))

private theorem gridZ_recurrence_kick (n p a : ℕ) (hn : 0 < n) (hp : p.Prime) :
    gridZ n p (a + 2) - (1 + (p : ℝ)⁻¹) * gridZ n p (a + 1) +
      (p : ℝ)⁻¹ * gridZ n p a = if a = 0 then gridKick n p else 0 := by
  have h := gridZ_recurrence n p a hn hp
  cases a with
  | zero =>
      simpa [gridKick, gridZ, gridCorrection] using h
  | succ a =>
      rw [gridCorrection_succ_zero] at h
      simpa using h

private noncomputable def gridClosed (n p a : ℕ) : ℝ :=
  gridZ n p 0 + gridU p a * (gridZ n p 1 - gridZ n p 0) +
    gridU p (a - 1) * gridKick n p

private theorem gridClosed_zero (n p : ℕ) : gridClosed n p 0 = gridZ n p 0 := by
  simp [gridClosed, gridU_zero]

private theorem gridClosed_one (n p : ℕ) : gridClosed n p 1 = gridZ n p 1 := by
  simp [gridClosed, gridU_succ, gridU_zero]

private theorem gridClosed_recurrence (n p a : ℕ) :
    gridClosed n p (a + 2) - (1 + (p : ℝ)⁻¹) * gridClosed n p (a + 1) +
      (p : ℝ)⁻¹ * gridClosed n p a = if a = 0 then gridKick n p else 0 := by
  cases a with
  | zero =>
      simp [gridClosed, gridU, Finset.sum_range_succ]
      ring
  | succ a =>
      have h0 := gridU_second p a
      have h1 := gridU_second p (a + 1)
      have hi0 : (a + 1) - 1 = a := by omega
      have hi1 : (a + 1 + 1) - 1 = a + 1 := by omega
      have hi2 : (a + 1 + 2) - 1 = a + 2 := by omega
      simp only [gridClosed, hi0, hi1, hi2, Nat.add_one_ne_zero, ↓reduceIte]
      linear_combination
        (gridZ n p 1 - gridZ n p 0) * h1 + (gridKick n p) * h0

/-- Closed form at every grid level including the correction at two. -/
theorem gridZ_closed (n p a : ℕ) (hn : 0 < n) (hp : p.Prime) :
    gridZ n p a = gridZ n p 0 +
      gridU p a * (gridZ n p 1 - gridZ n p 0) +
      gridU p (a - 1) * gridKick n p := by
  have hclosed (b : ℕ) : gridZ n p b = gridClosed n p b := by
    induction b using Nat.strong_induction_on with
    | h b ih =>
      cases b with
      | zero => exact (gridClosed_zero n p).symm
      | succ b =>
          cases b with
          | zero => simpa using (gridClosed_one n p).symm
          | succ b =>
              have h0 := ih b (by omega)
              have h1 := ih (b + 1) (by omega)
              have hz := gridZ_recurrence_kick n p b hn hp
              have hc := gridClosed_recurrence n p b
              rw [h0, h1] at hz
              have htarget : gridZ n p (b + 2) = gridClosed n p (b + 2) := by
                linarith [hz, hc]
              simpa [Nat.add_assoc] using htarget
  simpa only [gridClosed] using hclosed a

/-- The exceptional coefficient of the third basis function. -/
noncomputable def gridTwoMass (n : ℕ) : ℝ :=
  Real.pi * (∑ d ∈ Nat.divisors n, classRatio (-((8 * d : ℕ) : ℤ))) /
    (4 * Real.sqrt (n : ℝ))

theorem gridKick_eq (n p : ℕ) :
    gridKick n p = if p = 2 ∧ ¬ 2 ∣ n then gridTwoMass n else 0 := by
  by_cases hp2 : p = 2
  · subst p
    by_cases hnodd : ¬ 2 ∣ n
    · simp [gridKick, gridCorrection, gridTwoMass, hnodd]
      norm_num
    · simp [gridKick, gridCorrection, hnodd]
  · simp [gridKick, gridCorrection, hp2]

/-- Explicit geometric closed form, including the extra `U₂(a-1)` term. -/
theorem gridZ_closed_explicit (n p a : ℕ) (hn : 0 < n) (hp : p.Prime) :
    gridZ n p a = gridZ n p 0 +
      gridU p a * (gridZ n p 1 - gridZ n p 0) +
        if p = 2 ∧ ¬ 2 ∣ n then gridU 2 (a - 1) * gridTwoMass n else 0 := by
  rw [gridZ_closed n p a hn hp, gridKick_eq]
  by_cases hp2 : p = 2
  · subst p
    by_cases hnodd : ¬ 2 ∣ n
    · simp [hnodd]
    · simp [hnodd]
  · simp [hp2]

/-!
## Normalization used in the paper

Sil's classRatio is h/w. Each term of H in the paper is 2h/w.
The declarations below use H, Z and J exactly as printed.
-/

noncomputable def rayH (n : ℕ) : ℝ :=
  ∑ d ∈ discriminantDivisors n, 2 * classRatio (-(d : ℤ))

noncomputable def rayZ (n : ℕ) : ℝ :=
  Real.pi * rayH n / Real.sqrt (n : ℝ)

noncomputable def rayJ (n p : ℕ) : ℝ :=
  if p = 2 ∧ ¬ 2 ∣ n then
    ∑ d ∈ Nat.divisors n, 2 * classRatio (-((8 * d : ℕ) : ℤ))
  else 0

theorem rayH_eq (n : ℕ) : rayH n = 2 * classSum n := by
  simp only [rayH, classSum, Finset.mul_sum]

theorem rayZ_eq (n : ℕ) : rayZ n = 2 * normalizedClassSum n := by
  rw [rayZ, rayH_eq, normalizedClassSum]
  ring

theorem rayJ_eq (n p : ℕ) : rayJ n p = 2 * gridCorrection n p := by
  unfold rayJ gridCorrection
  split <;> simp only [Finset.mul_sum, mul_zero]

theorem rayH_mono (n q : ℕ) (hn : 0 < n) (hq : 0 < q) :
    (q : ℝ) * rayH n ≤ rayH (n * q ^ 2) := by
  rw [rayH_eq, rayH_eq]
  linarith [classSum_square_mono n q hn hq]

theorem rayZ_mono (n q : ℕ) (hn : 0 < n) (hq : 0 < q) :
    rayZ n ≤ rayZ (n * q ^ 2) := by
  rw [rayZ_eq, rayZ_eq]
  exact mul_le_mul_of_nonneg_left (normalizedClassSum_square_mono n q hn hq) (by norm_num)

theorem rayZ_eq_iff (n q : ℕ) (hn : 0 < n) (hq : 0 < q) :
    rayZ n = rayZ (n * q ^ 2) ↔ q = 1 ∨ rayH (n * q ^ 2) = 0 := by
  rw [rayZ_eq, rayZ_eq, rayH_eq]
  simp only [mul_right_inj' (show (2 : ℝ) ≠ 0 by norm_num),
    mul_eq_zero, OfNat.ofNat_ne_zero, false_or, normalizedClassSum_square_eq_iff n q hn hq]

theorem rayH_grid (n p : ℕ) (hn : 0 < n) (hp : p.Prime) :
    rayH (n * p ^ 4) + (p : ℝ) * rayH n =
      ((p : ℝ) + 1) * rayH (n * p ^ 2) + rayJ n p := by
  simp only [rayH_eq, rayJ_eq, gridCorrection]
  linarith [classSum_prime_grid n p hn hp]

theorem rayZ_grid (n p a : ℕ) (hn : 0 < n) (hp : p.Prime) :
    rayZ (n * p ^ (2 * (a + 2))) -
      (1 + (p : ℝ)⁻¹) * rayZ (n * p ^ (2 * (a + 1))) +
      (p : ℝ)⁻¹ * rayZ (n * p ^ (2 * a)) =
      Real.pi * rayJ (n * p ^ (2 * a)) p /
        ((p : ℝ) ^ (a + 2) * Real.sqrt (n : ℝ)) := by
  have h := gridZ_recurrence n p a hn hp
  unfold gridZ at h
  simp only [rayZ_eq, rayJ_eq]
  linear_combination 2 * h

theorem rayZ_closed (n p a : ℕ) (hn : 0 < n) (hp : p.Prime) :
    rayZ (n * p ^ (2 * a)) = rayZ n +
      gridU p a * (rayZ (n * p ^ 2) - rayZ n) +
      gridU p (a - 1) * (Real.pi * rayJ n p / ((p : ℝ) ^ 2 * Real.sqrt (n : ℝ))) := by
  have h := gridZ_closed n p a hn hp
  simp only [gridZ, gridKick, mul_zero, pow_zero, mul_one] at h
  simp only [rayZ_eq, rayJ_eq]
  linear_combination 2 * h

/-- The signed error is defined directly from the literal square-root floor sum. -/
noncomputable def rayError (n : ℕ) : ℝ :=
  (firstFloors n (n / 4) : ℝ) - ((n : ℝ) ^ 2 - 1) / 12 -
    (1 - ((n % 4 : ℕ) : ℝ)) * (n : ℝ) / 8

theorem rayError_exact (n : ℕ) (hn : 0 < n) :
    4 * rayError n =
      (Nat.floorRoot 2 n : ℝ) - 2 * rayH n -
        (if n % 4 = 1 ∨ n % 4 = 2 then 1 else 0) := by
  rw [rayError, quarter_class_formula n hn, rayH_eq]
  have hs : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hs with h | h | h | h
  · have h2 : n % 2 = 0 := by omega
    norm_num [h, h2]
    ring
  · have h2 : n % 2 = 1 := by omega
    norm_num [h, h2]
    ring
  · have h2 : n % 2 = 0 := by omega
    norm_num [h, h2]
    ring
  · have h2 : n % 2 = 1 := by omega
    norm_num [h, h2]
    ring

/-! ## Pointwise upper bounds for the signed error -/

noncomputable def endpointNumerator (N : ℕ) : ℝ :=
  (Nat.floorRoot 2 N : ℝ) - 4 * classSum N -
    if N % 4 = 1 ∨ N % 4 = 2 then 1 else 0

noncomputable def endpointError (N : ℕ) : ℝ :=
  endpointNumerator N / (4 * Real.sqrt (N : ℝ))

theorem endpointNumerator_exact (N : ℕ) (hN : 0 < N) :
    4 * rayError N = endpointNumerator N := by
  rw [rayError_exact N hN, rayH_eq, endpointNumerator]
  ring

private theorem ratio_nonneg (d : ℕ) : 0 ≤ classRatio (-(d : ℤ)) := by
  unfold classRatio
  positivity

private theorem classSum_ge_ratio (N d : ℕ) (hN : 0 < N)
    (hdiv : d ∣ N) (hdisc : isNegativeDiscriminantAbs d) :
    classRatio (-(d : ℤ)) ≤ classSum N := by
  have hmem : d ∈ discriminantDivisors N := by
    simp [discriminantDivisors, Nat.mem_divisors, hN.ne', hdiv, hdisc]
  have hsubset : ({d} : Finset ℕ) ⊆ discriminantDivisors N := by
    simpa using hmem
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsubset
    (fun x _ _ => ratio_nonneg x)
  simpa [classSum] using hle

private theorem ratio_three : classRatio (-3) = 1 / 6 := by
  norm_num [classRatio, orderUnitCount, orderClassNumber_minus_three]

private theorem ratio_four : classRatio (-4) = 1 / 4 := by
  norm_num [classRatio, orderUnitCount, orderClassNumber_minus_four]

private theorem ratio_ge_half {d : ℕ} (hd : isNegativeDiscriminantAbs d)
    (hd5 : 5 ≤ d) : (1 / 2 : ℝ) ≤ classRatio (-(d : ℤ)) := by
  have hdisc := (negativeDiscriminantAbs_iff d).mp hd
  have hclass := orderClassNumber_pos (-(d : ℤ)) hdisc.1 hdisc.2
  have hclassR : (1 : ℝ) ≤ (orderClassNumber (-(d : ℤ)) : ℝ) := by
    exact_mod_cast hclass
  have hne3 : -(d : ℤ) ≠ -3 := by omega
  have hne4 : -(d : ℤ) ≠ -4 := by omega
  unfold classRatio orderUnitCount
  simp [hne3, hne4]
  linarith

private theorem squarepart_decomp (N : ℕ) (hN : 0 < N) :
    ∃ b q : ℕ, 0 < b ∧ 0 < q ∧ q = Nat.floorRoot 2 N ∧ N = b * q ^ 2 := by
  let q := Nat.floorRoot 2 N
  have hq : 0 < q := Nat.pos_iff_ne_zero.mpr
    ((Nat.floorRoot_ne_zero).mpr ⟨by norm_num, hN.ne'⟩)
  have hdiv : q ^ 2 ∣ N := Nat.floorRoot_pow_dvd
  have hle : q ^ 2 ≤ N := Nat.le_of_dvd hN hdiv
  let b := N / q ^ 2
  have hb : 0 < b := Nat.div_pos hle (pow_pos hq _)
  refine ⟨b, q, hb, hq, rfl, ?_⟩
  simpa [b, mul_comm] using (Nat.mul_div_cancel' hdiv).symm

private theorem sqrt_mul_square (b q : ℕ) :
    Real.sqrt ((b * q ^ 2 : ℕ) : ℝ) = Real.sqrt (b : ℝ) * (q : ℝ) := by
  have hbR : 0 ≤ (b : ℝ) := by positivity
  have hleft : 0 ≤ Real.sqrt ((b * q ^ 2 : ℕ) : ℝ) := Real.sqrt_nonneg _
  have hright : 0 ≤ Real.sqrt (b : ℝ) * (q : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hsq : (Real.sqrt ((b * q ^ 2 : ℕ) : ℝ)) ^ 2 =
      (Real.sqrt (b : ℝ) * (q : ℝ)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hbR]
    push_cast
    ring
  nlinarith

private theorem odd_square_mod_four {q : ℕ} (hodd : ¬ 2 ∣ q) : q ^ 2 % 4 = 1 := by
  have hmod : q % 4 = 1 ∨ q % 4 = 3 := by
    have hlt := Nat.mod_lt q (by norm_num : 0 < 4)
    omega
  rcases hmod with h | h
  · rw [pow_two, Nat.mul_mod, h]
  · rw [pow_two, Nat.mul_mod, h]

private theorem squarepart_odd_of_mod_nonzero {N b q : ℕ}
    (hdecomp : N = b * q ^ 2) (hmod : N % 4 ≠ 0) : ¬ 2 ∣ q := by
  intro h2q
  obtain ⟨t, ht⟩ := h2q
  have h4N : 4 ∣ N := by
    refine ⟨b * t ^ 2, ?_⟩
    rw [hdecomp, ht]
    ring
  exact hmod (Nat.mod_eq_zero_of_dvd h4N)

private theorem base_mod_of_odd {N b q : ℕ} (hdecomp : N = b * q ^ 2)
    (hodd : ¬ 2 ∣ q) : b % 4 = N % 4 := by
  have hqmod := odd_square_mod_four hodd
  rw [hdecomp, Nat.mul_mod, hqmod]
  simp

private theorem classSum_ge_quarter_of_four_dvd {N : ℕ} (hN : 0 < N)
    (h4 : 4 ∣ N) : (1 / 4 : ℝ) ≤ classSum N := by
  have h := classSum_ge_ratio N 4 hN h4 (by decide)
  simpa [ratio_four] using h

private theorem classSum_three_lower : (1 / 6 : ℝ) ≤ classSum 3 := by
  have h := classSum_ge_ratio 3 3 (by norm_num) (dvd_refl 3) (by decide)
  simpa [ratio_three] using h

private theorem sqrt_nat_ge_one (b : ℕ) (hb : 0 < b) :
    1 ≤ Real.sqrt (b : ℝ) := by
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ b),
    Real.sqrt_nonneg (b : ℝ)]

private theorem sqrt_nat_ge_sqrt_two (b : ℕ) (hb : 2 ≤ b) :
    Real.sqrt (2 : ℝ) ≤ Real.sqrt (b : ℝ) := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ b),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_nonneg (b : ℝ), Real.sqrt_nonneg (2 : ℝ)]

private theorem endpointError_le_of_numerator {N : ℕ} (hN : 0 < N)
    (K : ℝ) (hbound : endpointNumerator N ≤ K * Real.sqrt (N : ℝ)) :
    endpointError N ≤ K / 4 := by
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
  unfold endpointError
  apply (div_le_iff₀ (by positivity : 0 < 4 * Real.sqrt (N : ℝ))).2
  nlinarith

private theorem classSum_ge_eighth_root_of_four (N b q : ℕ)
    (_hN : 0 < N) (hb : 0 < b) (hq : 0 < q)
    (hdecomp : N = b * q ^ 2) (hfour : N % 4 = 0) :
    (q : ℝ) / 8 ≤ classSum N := by
  by_cases heven : 2 ∣ q
  · let t := q / 2
    have hqt : q = 2 * t := by omega
    have ht : 0 < t := by omega
    have hbase : (1 / 4 : ℝ) ≤ classSum (4 * b) :=
      classSum_ge_quarter_of_four_dvd (by positivity) ⟨b, by ring⟩
    have hN' : N = (4 * b) * t ^ 2 := by rw [hdecomp, hqt]; ring
    have hm := classSum_square_mono (4 * b) t (by positivity) ht
    rw [← hN'] at hm
    have htR : (0 : ℝ) ≤ t := by positivity
    have hqtR : (q : ℝ) = 2 * (t : ℝ) := by exact_mod_cast hqt
    nlinarith
  · have hbmod : b % 4 = 0 := by
      have h := base_mod_of_odd hdecomp heven
      omega
    have hbase : (1 / 4 : ℝ) ≤ classSum b :=
      classSum_ge_quarter_of_four_dvd hb (Nat.dvd_of_mod_eq_zero hbmod)
    have hm := classSum_square_mono b q hb hq
    rw [← hdecomp] at hm
    have hqR : (0 : ℝ) ≤ q := by positivity
    nlinarith

/-- Every positive modulus congruent to zero modulo four lies below the
manuscript's proposed upper endpoint. -/
theorem endpoint_upper_zero (N : ℕ) (hN : 0 < N) (hmod : N % 4 = 0) :
    endpointError N ≤ 1 / 8 := by
  obtain ⟨b, q, hb, hq, hroot, hdecomp⟩ := squarepart_decomp N hN
  have hS := classSum_ge_eighth_root_of_four N b q hN hb hq hdecomp hmod
  have hs : (q : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [hdecomp, sqrt_mul_square]
    have hbS := sqrt_nat_ge_one b hb
    have hqR : (0 : ℝ) ≤ q := by positivity
    nlinarith
  have hbound : endpointNumerator N ≤ (1 / 2 : ℝ) * Real.sqrt (N : ℝ) := by
    simp [endpointNumerator, hmod, ← hroot]
    linarith
  calc
    endpointError N ≤ (1 / 2 : ℝ) / 4 :=
      endpointError_le_of_numerator hN (1 / 2) hbound
    _ = 1 / 8 := by ring

/-- Universal upper bound on the one-mod-four class. -/
theorem endpoint_upper_one (N : ℕ) (hN : 0 < N) (hmod : N % 4 = 1) :
    endpointError N ≤ 1 / 4 := by
  obtain ⟨b, q, hb, hq, hroot, hdecomp⟩ := squarepart_decomp N hN
  have hs : (q : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [hdecomp, sqrt_mul_square]
    have hbS := sqrt_nat_ge_one b hb
    have hqR : (0 : ℝ) ≤ q := by positivity
    nlinarith
  have hS := classSum_nonneg N
  apply endpointError_le_of_numerator hN 1
  simp [endpointNumerator, hmod, ← hroot]
  linarith

/-- Universal upper bound on the two-mod-four class. -/
theorem endpoint_upper_two (N : ℕ) (hN : 0 < N) (hmod : N % 4 = 2) :
    endpointError N ≤ 1 / (4 * Real.sqrt 2) := by
  obtain ⟨b, q, hb, hq, hroot, hdecomp⟩ := squarepart_decomp N hN
  have hodd : ¬ 2 ∣ q := squarepart_odd_of_mod_nonzero hdecomp (by omega)
  have hbmod : b % 4 = 2 := by
    have h := base_mod_of_odd hdecomp hodd
    omega
  have hb2 : 2 ≤ b := by omega
  have hs : Real.sqrt (2 : ℝ) * (q : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [hdecomp, sqrt_mul_square]
    have hbS := sqrt_nat_ge_sqrt_two b hb2
    have hqR : (0 : ℝ) ≤ q := by positivity
    nlinarith
  have hS := classSum_nonneg N
  have hs2 : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hratio : (q : ℝ) ≤ (1 / Real.sqrt (2 : ℝ)) * Real.sqrt (N : ℝ) := by
    calc
      (q : ℝ) ≤ Real.sqrt (N : ℝ) / Real.sqrt 2 :=
        (le_div_iff₀ hs2).2 (by nlinarith [hs])
      _ = (1 / Real.sqrt 2) * Real.sqrt (N : ℝ) := by ring
  have hbound : endpointNumerator N ≤ (1 / Real.sqrt (2 : ℝ)) * Real.sqrt (N : ℝ) := by
    simp [endpointNumerator, hmod, ← hroot, one_div] at hratio ⊢
    linarith
  calc
    endpointError N ≤ (1 / Real.sqrt (2 : ℝ)) / 4 :=
      endpointError_le_of_numerator hN (1 / Real.sqrt 2) hbound
    _ = 1 / (4 * Real.sqrt 2) := by ring

/-- Universal upper bound on the three-mod-four class. -/
theorem endpoint_upper_three (N : ℕ) (hN : 0 < N) (hmod : N % 4 = 3) :
    endpointError N ≤ 1 / (12 * Real.sqrt 3) := by
  obtain ⟨b, q, hb, hq, hroot, hdecomp⟩ := squarepart_decomp N hN
  have hodd : ¬ 2 ∣ q := squarepart_odd_of_mod_nonzero hdecomp (by omega)
  have hbmod : b % 4 = 3 := by
    have h := base_mod_of_odd hdecomp hodd
    omega
  have hb3 : 3 ≤ b := by omega
  have hs3 : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  by_cases hb_eq : b = 3
  · subst b
    have hS := classSum_square_mono 3 q (by norm_num) hq
    rw [← hdecomp] at hS
    have hbase := classSum_three_lower
    have hs : Real.sqrt (N : ℝ) = Real.sqrt (3 : ℝ) * (q : ℝ) := by
      rw [hdecomp, sqrt_mul_square]
      norm_num
    have hbound : endpointNumerator N ≤
        (1 / (3 * Real.sqrt (3 : ℝ))) * Real.sqrt (N : ℝ) := by
      simp [endpointNumerator, hmod, ← hroot]
      rw [hs]
      have hs_sq : (Real.sqrt (3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hqR : (0 : ℝ) ≤ q := by positivity
      field_simp
      nlinarith
    calc
      endpointError N ≤ (1 / (3 * Real.sqrt (3 : ℝ))) / 4 :=
        endpointError_le_of_numerator hN (1 / (3 * Real.sqrt 3)) hbound
      _ = 1 / (12 * Real.sqrt 3) := by ring
  · have hb7 : 7 ≤ b := by omega
    have hdisc : isNegativeDiscriminantAbs b := ⟨hb, Or.inr hbmod⟩
    have hr := ratio_ge_half hdisc (by omega)
    have hbase := classSum_ge_ratio b b hb (dvd_refl b) hdisc
    have hS := classSum_square_mono b q hb hq
    rw [← hdecomp] at hS
    have hqR : (0 : ℝ) ≤ q := by positivity
    have hnum : endpointNumerator N ≤ 0 := by
      simp [endpointNumerator, hmod, ← hroot]
      nlinarith
    have hs : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    have hK : 0 ≤ 1 / (3 * Real.sqrt (3 : ℝ)) := by positivity
    have hbound : endpointNumerator N ≤
        (1 / (3 * Real.sqrt (3 : ℝ))) * Real.sqrt (N : ℝ) := by nlinarith
    calc
      endpointError N ≤ (1 / (3 * Real.sqrt (3 : ℝ))) / 4 :=
        endpointError_le_of_numerator hN (1 / (3 * Real.sqrt 3)) hbound
      _ = 1 / (12 * Real.sqrt 3) := by ring

theorem endpointError_eq_literal (N : ℕ) (hN : 0 < N) :
    endpointError N = rayError N / Real.sqrt (N : ℝ) := by
  rw [endpointError, ← endpointNumerator_exact N hN]
  ring

theorem literal_upper_zero (N : ℕ) (hN : 0 < N) (hmod : N % 4 = 0) :
    rayError N / Real.sqrt (N : ℝ) ≤ 1 / 8 := by
  rw [← endpointError_eq_literal N hN]
  exact endpoint_upper_zero N hN hmod

theorem literal_upper_one (N : ℕ) (hN : 0 < N) (hmod : N % 4 = 1) :
    rayError N / Real.sqrt (N : ℝ) ≤ 1 / 4 := by
  rw [← endpointError_eq_literal N hN]
  exact endpoint_upper_one N hN hmod

theorem literal_upper_two (N : ℕ) (hN : 0 < N) (hmod : N % 4 = 2) :
    rayError N / Real.sqrt (N : ℝ) ≤ 1 / (4 * Real.sqrt 2) := by
  rw [← endpointError_eq_literal N hN]
  exact endpoint_upper_two N hN hmod

theorem literal_upper_three (N : ℕ) (hN : 0 < N) (hmod : N % 4 = 3) :
    rayError N / Real.sqrt (N : ℝ) ≤ 1 / (12 * Real.sqrt 3) := by
  rw [← endpointError_eq_literal N hN]
  exact endpoint_upper_three N hN hmod

/-! ## Which moduli attain an upper bound? -/

private theorem classSum_three_exact : classSum 3 = 1 / 6 := by
  have hdiv : discriminantDivisors 3 = {3} := by decide
  simp [classSum, hdiv, ratio_three]

private theorem classSum_four_exact : classSum 4 = 1 / 4 := by
  have hdiv : discriminantDivisors 4 = {4} := by decide
  simp [classSum, hdiv, ratio_four]

private theorem endpointError_lt_of_numerator {N : ℕ} (hN : 0 < N)
    (K : ℝ) (hbound : endpointNumerator N < K * Real.sqrt (N : ℝ)) :
    endpointError N < K / 4 := by
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
  unfold endpointError
  apply (div_lt_iff₀ (by positivity : 0 < 4 * Real.sqrt (N : ℝ))).2
  nlinarith

theorem literal_upper_one_strict (N : ℕ) (hN : 0 < N) (hmod : N % 4 = 1) :
    rayError N / Real.sqrt (N : ℝ) < 1 / 4 := by
  obtain ⟨b, q, hb, hq, hroot, hdecomp⟩ := squarepart_decomp N hN
  have hs : (q : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [hdecomp, sqrt_mul_square]
    have hbS := sqrt_nat_ge_one b hb
    have hqR : (0 : ℝ) ≤ q := by positivity
    nlinarith
  have hS := classSum_nonneg N
  have hbound : endpointNumerator N < Real.sqrt (N : ℝ) := by
    simp [endpointNumerator, hmod, ← hroot]
    linarith
  rw [← endpointError_eq_literal N hN]
  simpa using endpointError_lt_of_numerator hN 1 (by simpa using hbound)

theorem literal_upper_two_strict (N : ℕ) (hN : 0 < N) (hmod : N % 4 = 2) :
    rayError N / Real.sqrt (N : ℝ) < 1 / (4 * Real.sqrt 2) := by
  obtain ⟨b, q, hb, hq, hroot, hdecomp⟩ := squarepart_decomp N hN
  have hodd : ¬ 2 ∣ q := squarepart_odd_of_mod_nonzero hdecomp (by omega)
  have hbmod : b % 4 = 2 := by
    have h := base_mod_of_odd hdecomp hodd
    omega
  have hb2 : 2 ≤ b := by omega
  have hs : Real.sqrt (2 : ℝ) * (q : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [hdecomp, sqrt_mul_square]
    have hbS := sqrt_nat_ge_sqrt_two b hb2
    have hqR : (0 : ℝ) ≤ q := by positivity
    nlinarith
  have hS := classSum_nonneg N
  have hs2 : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hratio : (q : ℝ) ≤ (1 / Real.sqrt (2 : ℝ)) * Real.sqrt (N : ℝ) := by
    calc
      (q : ℝ) ≤ Real.sqrt (N : ℝ) / Real.sqrt 2 :=
        (le_div_iff₀ hs2).2 (by nlinarith [hs])
      _ = (1 / Real.sqrt 2) * Real.sqrt (N : ℝ) := by ring
  have hbound : endpointNumerator N <
      (1 / Real.sqrt (2 : ℝ)) * Real.sqrt (N : ℝ) := by
    simp [endpointNumerator, hmod, ← hroot, one_div] at hratio ⊢
    linarith
  rw [← endpointError_eq_literal N hN]
  calc
    endpointError N < (1 / Real.sqrt (2 : ℝ)) / 4 :=
      endpointError_lt_of_numerator hN (1 / Real.sqrt 2) hbound
    _ = 1 / (4 * Real.sqrt 2) := by ring

theorem literal_upper_zero_eq_iff (N : ℕ) (hN : 0 < N) (hmod : N % 4 = 0) :
    rayError N / Real.sqrt (N : ℝ) = 1 / 8 ↔ N = 4 := by
  constructor
  · intro heLiteral
    have he : endpointError N = 1 / 8 := by
      rw [endpointError_eq_literal N hN]
      exact heLiteral
    obtain ⟨b, q, hb, hq, hroot, hdecomp⟩ := squarepart_decomp N hN
    have hS := classSum_ge_eighth_root_of_four N b q hN hb hq hdecomp hmod
    have hs : (q : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [hdecomp, sqrt_mul_square]
      have hbS := sqrt_nat_ge_one b hb
      have hqR : (0 : ℝ) ≤ q := by positivity
      nlinarith
    have hspos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
    have he' : endpointNumerator N = (1 / 8 : ℝ) * (4 * Real.sqrt (N : ℝ)) := by
      have hden : 4 * Real.sqrt (N : ℝ) ≠ 0 := by positivity
      dsimp [endpointError] at he
      field_simp [hden] at he
      linarith
    have hnum : (q : ℝ) - 4 * classSum N = Real.sqrt (N : ℝ) / 2 := by
      simp [endpointNumerator, hmod, ← hroot] at he'
      linarith
    have hqeq : (q : ℝ) = Real.sqrt (N : ℝ) := by linarith
    have hSeq : classSum N = (q : ℝ) / 8 := by linarith
    have hb1 : b = 1 := by
      by_contra hbne
      have hb2 : 2 ≤ b := by omega
      have hb2R : (2 : ℝ) ≤ b := by exact_mod_cast hb2
      have hqR : (0 : ℝ) < q := by exact_mod_cast hq
      have hNreal : (N : ℝ) = (b : ℝ) * (q : ℝ) ^ 2 := by exact_mod_cast hdecomp
      have hsq : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) :=
        Real.sq_sqrt (by positivity)
      have hmul := mul_le_mul_of_nonneg_right hb2R (sq_nonneg (q : ℝ))
      nlinarith [sq_pos_of_pos hqR]
    have hNq : N = q ^ 2 := by simpa [hb1] using hdecomp
    have heven : 2 ∣ q := by
      by_contra hodd
      have hqmod := odd_square_mod_four hodd
      rw [hNq, hqmod] at hmod
      omega
    let t := q / 2
    have hqt : q = 2 * t := by omega
    have ht : 0 < t := by omega
    have hN4 : N = 4 * t ^ 2 := by rw [hNq, hqt]; ring
    have htarget : 0 < classSum (4 * t ^ 2) := by
      rw [← hN4, hSeq, hqt]
      have htR : (0 : ℝ) < t := by exact_mod_cast ht
      push_cast
      nlinarith
    by_cases ht1 : t = 1
    · rw [ht1] at hN4
      norm_num at hN4
      exact hN4
    · have htbig : 1 < t := by omega
      have hstrict := classSum_square_strict_of_positive_target 4 t
        (by norm_num) htbig htarget
      rw [← hN4, classSum_four_exact, hSeq, hqt] at hstrict
      have htR : (0 : ℝ) < t := by exact_mod_cast ht
      push_cast at hstrict
      nlinarith
  · intro h4
    subst N
    rw [← endpointError_eq_literal 4 (by norm_num)]
    have hroot4 : Nat.floorRoot 2 4 = 2 := by
      simpa using (Nat.floorRoot_pow_self (by norm_num : 2 ≠ 0) 2)
    norm_num [endpointError, endpointNumerator, classSum_four_exact, hroot4]

theorem literal_upper_three_eq_iff (N : ℕ) (hN : 0 < N) (hmod : N % 4 = 3) :
    rayError N / Real.sqrt (N : ℝ) = 1 / (12 * Real.sqrt 3) ↔ N = 3 := by
  constructor
  · intro heLiteral
    have he : endpointError N = 1 / (12 * Real.sqrt 3) := by
      rw [endpointError_eq_literal N hN]
      exact heLiteral
    obtain ⟨b, q, hb, hq, hroot, hdecomp⟩ := squarepart_decomp N hN
    have hodd : ¬ 2 ∣ q := squarepart_odd_of_mod_nonzero hdecomp (by omega)
    have hbmod : b % 4 = 3 := by
      have h := base_mod_of_odd hdecomp hodd
      omega
    have hb3 : 3 ≤ b := by omega
    have hs3 : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    by_cases hb_eq : b = 3
    · subst b
      have hs : Real.sqrt (N : ℝ) = Real.sqrt (3 : ℝ) * (q : ℝ) := by
        rw [hdecomp, sqrt_mul_square]
        norm_num
      have hratio : (1 / (3 * Real.sqrt (3 : ℝ))) * Real.sqrt (N : ℝ) =
          (q : ℝ) / 3 := by
        rw [hs]
        field_simp
      by_cases hq1 : q = 1
      · simpa [hq1] using hdecomp
      · have hqbig : 1 < q := by omega
        have htarget : 0 < classSum (3 * q ^ 2) := by
          have hbase := classSum_three_lower
          have hm := classSum_square_mono 3 q (by norm_num) hq
          have hqR : (0 : ℝ) < q := by exact_mod_cast hq
          nlinarith
        have hstrict := classSum_square_strict_of_positive_target 3 q
          (by norm_num) hqbig htarget
        rw [← hdecomp, classSum_three_exact] at hstrict
        have hS : (q : ℝ) / 6 < classSum N := by nlinarith
        have hbound : endpointNumerator N <
            (1 / (3 * Real.sqrt (3 : ℝ))) * Real.sqrt (N : ℝ) := by
          rw [hratio]
          simp [endpointNumerator, hmod, ← hroot]
          linarith
        have hlt := endpointError_lt_of_numerator hN
          (1 / (3 * Real.sqrt 3)) hbound
        have hval : (1 / (3 * Real.sqrt (3 : ℝ))) / 4 =
            1 / (12 * Real.sqrt 3) := by ring
        rw [hval] at hlt
        exact False.elim ((ne_of_lt hlt) he)
    · have hb7 : 7 ≤ b := by omega
      have hdisc : isNegativeDiscriminantAbs b := ⟨hb, Or.inr hbmod⟩
      have hr := ratio_ge_half hdisc (by omega)
      have hbase := classSum_ge_ratio b b hb (dvd_refl b) hdisc
      have hS := classSum_square_mono b q hb hq
      rw [← hdecomp] at hS
      have hqR : (0 : ℝ) ≤ q := by positivity
      have hnum : endpointNumerator N ≤ 0 := by
        simp [endpointNumerator, hmod, ← hroot]
        nlinarith
      have hK : 0 < 1 / (3 * Real.sqrt (3 : ℝ)) := by positivity
      have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
      have hbound : endpointNumerator N <
          (1 / (3 * Real.sqrt (3 : ℝ))) * Real.sqrt (N : ℝ) := by nlinarith
      have hlt := endpointError_lt_of_numerator hN
        (1 / (3 * Real.sqrt 3)) hbound
      have hval : (1 / (3 * Real.sqrt (3 : ℝ))) / 4 =
          1 / (12 * Real.sqrt 3) := by ring
      rw [hval] at hlt
      exact False.elim ((ne_of_lt hlt) he)
  · intro h3
    subst N
    rw [← endpointError_eq_literal 3 (by norm_num)]
    have hroot3 : Nat.floorRoot 2 3 = 1 := by
      have hs : Squarefree (3 : ℕ) := by
        apply Nat.squarefree_iff_prime_squarefree.mpr
        intro p hp hd
        have hb := Nat.le_of_dvd (by omega : 0 < 3) hd
        nlinarith [hp.two_le]
      have hu : IsUnit (Nat.floorRoot 2 3) := hs _ (by
        simpa [pow_two] using (Nat.floorRoot_pow_dvd (n := 2) (a := 3)))
      simpa [Nat.isUnit_iff] using hu
    norm_num [endpointError, endpointNumerator, classSum_three_exact, hroot3]
    ring

end Principia.MathDB.Problem357173
