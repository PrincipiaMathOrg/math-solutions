import CD

/-!
# The exact cost of the inner minus in Chamberland–Dilcher (7.1)

All exponents are positive. The printed right side exceeds the actual
sum by at least four. Equality occurs at 15. We use the minimum of an
explicit nonprincipal form, avoiding any genus-theory assumption.
-/
namespace Principia.MathDB.ChamberlandDilcher
open SquareResidue
noncomputable section

private lemma no_one (p q : ℕ) (hp : 5 ≤ p) (hq : 3 ≤ q) (x y : ℤ) :
    (p:ℤ)*(2*x+y)^2 + (q:ℤ)*y^2 ≠ 4 := by
  have hp' : 5 ≤ (p:ℤ) := by exact_mod_cast hp
  have hq' : 3 ≤ (q:ℤ) := by exact_mod_cast hq
  intro h
  have e : 2*x+y = 0 := by
    by_contra hne
    have h1 : 1 ≤ (2*x+y)^2 := by
      rcases lt_or_gt_of_ne hne with hlt|hgt
      · have : 2*x+y ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ 2*x+y := by omega
        nlinarith
    linarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ (p:ℤ) by omega),
      mul_nonneg (show 0 ≤ (q:ℤ) by omega) (sq_nonneg y)]
  rw [e] at h
  by_cases hy : y = 0
  · simp [hy] at h
  · have hy2 : 4 ≤ y^2 := by
      rcases lt_or_gt_of_ne hy with hlt|hgt
      · have : y ≤ -2 := by omega
        nlinarith
      · have : 2 ≤ y := by omega
        nlinarith
    linarith [mul_le_mul_of_nonneg_left hy2 (show 0 ≤ (q:ℤ) by omega)]

/-- A second class is represented by (p,p,(p+q)/4). -/
theorem mixed_class_lower (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp4 : p%4 = 1) (hq4 : q%4 = 3) :
    2 ≤ hStar (p*q) := by
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by omega
  let u := (p+q)/4
  have hu : p+q = 4*u := by unfold u; omega
  have hcp : p.Coprime u := by
    apply Nat.Coprime.of_dvd_right (show u ∣ p+q from ⟨4,by rw [hu,mul_comm]⟩)
    exact Nat.coprime_self_add_right.mpr ((Nat.coprime_primes hp hq).mpr (by omega))
  have hpq : 15 ≤ p*q := Nat.mul_le_mul hp5 hq3
  have he : (p:ℤ)+q = 4*(u:ℤ) := by exact_mod_cast hu
  let D := -((p*q : ℕ) : ℤ)
  have hD : D < 0 := by unfold D; omega
  have hD4 : D % 4 = 1 := by
    have h : (p*q)%4=3 := by rw [Nat.mul_mod,hp4,hq4]
    unfold D
    omega
  let F : PrimitivePositiveForm D := principalForm D hD (.inr hD4)
  let G : PrimitivePositiveForm D :=
    { a := p
      b := p
      c := u
      positive := by omega
      discriminant := by
        unfold D
        rw [Nat.cast_mul]
        linear_combination (p:ℤ) * he
      primitive := by
        rw [Int.gcd_natCast_natCast, Int.gcd_natCast_natCast, hcp.gcd_eq_one]
        simp }
  have nev : ¬ properChange F G := by
    rintro ⟨A,hA⟩
    let v : Fin 2 → ℤ := ![1,0]
    let w := (A : Matrix (Fin 2) (Fin 2) ℤ).mulVec v
    have hF : F.eval v = 1 := by simp [F,v,PrimitivePositiveForm.eval,principalForm]
    have hh : (p:ℤ)*(w 0)^2 + p*w 0*w 1 + u*(w 1)^2 = 1 :=
      (hA v).symm.trans hF
    apply no_one p q hp5 hq3 (w 0) (w 1)
    linear_combination 4*hh + (w 1)^2 * he
  let _ : Finite (FormClass D) := finite_FormClass D hD
  let cl : PrimitivePositiveForm D → FormClass D :=
    fun f => Quotient.mk (Relation.EqvGen.setoid properChange) f
  have hne : cl F ≠ cl G := by
    intro h
    exact nev ((properChange_eqvGen_iff F G).mp (Quotient.exact h))
  let _ : Nontrivial (FormClass D) := ⟨cl F, cl G, hne⟩
  have hcard : 2 ≤ orderClassNumber D := Finite.one_lt_card (α := FormClass D)
  have hcast : (2:ℝ) ≤ (orderClassNumber D : ℝ) := by exact_mod_cast hcard
  have hh : orderUnitCount D = 2 := by
    unfold orderUnitCount D
    split_ifs <;> omega
  change (2:ℝ) ≤ 2 * ((orderClassNumber D : ℝ) / (orderUnitCount D : ℝ))
  rw [hh, Nat.cast_ofNat]
  linarith

/-- Right-hand side of (7.1) in v1, exactly as printed. -/
def printed71 (p q a b : ℕ) : ℝ :=
  (((p^(a+1)*q^(b+1) : ℕ) : ℝ) - p^((a+1)/2)*q^((b+1)/2)) / 2 -
    geomU q (b/2+1) *
      ((geomU p ((a+1)/2+1) -
        (jacobiSym (p:ℤ) q : ℝ) * geomU p ((a+1)/2)) * hStar q -
       geomU p (a/2+1) * hStar (p*q))

def signGap (p q a b : ℕ) : ℝ :=
  printed71 p q a b - (residueSum (p^(a+1)*q^(b+1)) : ℝ) / (p^(a+1)*q^(b+1))

theorem signGap_exact (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp4 : p%4 = 1) (hq4 : q%4 = 3) :
    signGap p q a b = 2 * geomU q (b/2+1) * geomU p (a/2+1) * hStar (p*q) := by
  unfold signGap printed71
  rw [corrected71_full p q a b hp hq (by omega) hp4 hq4]
  ring

private lemma one_le_geomU (p m : ℕ) : 1 ≤ geomU p (m+1) := by
  unfold geomU
  rw [Finset.sum_range_succ', pow_zero]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => by positivity)

theorem signGap_lower (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp4 : p%4 = 1) (hq4 : q%4 = 3) :
    4 ≤ signGap p q a b := by
  rw [signGap_exact p q a b hp hq hp4 hq4]
  have hp1 := one_le_geomU p (a/2)
  have hq1 := one_le_geomU q (b/2)
  have h2 := mixed_class_lower p q hp hq hp4 hq4
  calc
    (4:ℝ) = 2 * 1 * 1 * 2 := by norm_num
    _ ≤ _ := by gcongr

private lemma geomU_eq_one (p m : ℕ) (hp : p.Prime) :
    geomU p (m+1) = 1 ↔ m = 0 := by
  cases m with
  | zero => simp [geomU]
  | succ m =>
    have hl := one_le_geomU p m
    have h0 : 0 < p := hp.pos
    have he : geomU p (m+1+1) = geomU p (m+1) + (p:ℝ)^(m+1) :=
      Finset.sum_range_succ _ _
    have ht : 1 < geomU p (m+1+1) := by
      rw [he]
      exact lt_add_of_le_of_pos hl (by positivity)
    simp [ht.ne']

theorem signGap_four_iff (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp4 : p%4 = 1) (hq4 : q%4 = 3) :
    signGap p q a b = 4 ↔ a+1 ≤ 2 ∧ b+1 ≤ 2 ∧ hStar (p*q) = 2 := by
  rw [signGap_exact p q a b hp hq hp4 hq4]
  have hp1 := one_le_geomU p (a/2)
  have hq1 := one_le_geomU q (b/2)
  have h2 := mixed_class_lower p q hp hq hp4 hq4
  have ep : geomU p (a/2+1) = 1 ↔ a+1 ≤ 2 := by
    rw [geomU_eq_one p _ hp]; omega
  have eq : geomU q (b/2+1) = 1 ↔ b+1 ≤ 2 := by
    rw [geomU_eq_one q _ hq]; omega
  rw [← ep, ← eq]
  constructor
  · intro e
    have he : 2 * geomU q (b/2+1) * geomU p (a/2+1) ≤ 2 := by
      have h := mul_le_mul_of_nonneg_left h2
        (show 0 ≤ 2 * geomU q (b/2+1) * geomU p (a/2+1) by positivity)
      linarith
    have hex : geomU p (a/2+1) = 1 := by nlinarith
    have hey : geomU q (b/2+1) = 1 := by nlinarith
    rw [hex, hey] at e
    exact ⟨hex,hey,by linarith⟩
  · rintro ⟨h1,h2',h3⟩
    rw [h1,h2',h3]
    norm_num

theorem signGap_sharp : signGap 5 3 0 0 = 4 := by
  apply (signGap_four_iff 5 3 0 0 (by decide) (by decide) rfl rfl).mpr
  exact ⟨by decide, by decide, hStar_fifteen⟩

private theorem prime_hStar (q : ℕ) (hq : q.Prime) (hq4 : q%4 = 3) :
    hStar q = ((q:ℝ)-1)/2 - (residueSum q : ℝ)/q := by
  have h := squarefree_odd_residue q hq.squarefree (by omega)
  have e : q.divisors.filter (fun d => d%4 = 3) = {q} := by
    rw [hq.divisors]
    ext d
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [e, Finset.sum_singleton] at h
  linarith

private theorem two_from_residues (p q x y : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp4 : p%4 = 1) (hq4 : q%4 = 3)
    (hx : residueSum (p*q) = x) (hy : residueSum q = y)
    (hc : 2*x + 4*(p*q) + p*q*q = p*q*(p*q) + 2*p*y) :
    hStar (p*q) = 2 := by
  have h := corrected71_squarefree_product p q hp hq (by omega) hp4 hq4
  rw [prime_hStar q hq hq4, hx, hy] at h
  have hh := congrArg (Nat.cast : ℕ → ℝ) hc
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hh
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hq' : (0:ℝ) < q := by exact_mod_cast hq.pos
  rw [Nat.cast_mul] at h
  field_simp at h
  apply mul_left_cancel₀ (show 2*(p:ℝ)*q ≠ 0 by positivity)
  linarith

/-- The mixed pairs left by the classical class-number-two list.
The finite verification below is independent of its exhaustiveness. -/
def listedPair (p q : ℕ) : Prop :=
  (p=5 ∧ q=3) ∨
  (p=5 ∧ q=7) ∨
  (p=17 ∧ q=3) ∨
  (p=13 ∧ q=7) ∨
  (p=5 ∧ q=23) ∨
  (p=41 ∧ q=3) ∨
  (p=17 ∧ q=11) ∨
  (p=5 ∧ q=47) ∨
  (p=89 ∧ q=3) ∨
  (p=13 ∧ q=31) ∨
  (p=61 ∧ q=7)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem listed_hStar (p q : ℕ) (h : listedPair p q) :
    hStar (p*q) = 2 := by
  unfold listedPair at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact two_from_residues 5 3 70 2 (by decide) (by decide) rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide)
  · exact two_from_residues 5 7 490 14 (by decide) (by decide) rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide)
  · exact two_from_residues 17 3 1156 2 (by decide) (by decide) rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide)
  · exact two_from_residues 13 7 3822 14 (by decide) (by decide) rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide)
  · exact two_from_residues 5 23 5980 184 (by decide) (by decide) rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide)
  · exact two_from_residues 41 3 7216 2 (by decide) (by decide) rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide)
  · exact two_from_residues 17 11 16830 44 (by decide) (by decide) rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide)
  · exact two_from_residues 5 47 25850 846 (by decide) (by decide) rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide)
  · exact two_from_residues 89 3 34888 2 (by decide) (by decide) rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide)
  · exact two_from_residues 13 31 78988 372 (by decide) (by decide) rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide)
  · exact two_from_residues 61 7 89670 14 (by decide) (by decide) rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide)

/-- All 11 × 4 equality witnesses, with a+1 and b+1 as exponents. -/
theorem listed_signGap (p q a b : ℕ) (h : listedPair p q)
    (ha : a+1 ≤ 2) (hb : b+1 ≤ 2) : signGap p q a b = 4 := by
  have hr : p.Prime ∧ q.Prime ∧ p%4 = 1 ∧ q%4 = 3 := by
    unfold listedPair at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  exact (signGap_four_iff p q a b hr.1 hr.2.1 hr.2.2.1 hr.2.2.2).mpr
    ⟨ha, hb, listed_hStar p q h⟩

end
end Principia.MathDB.ChamberlandDilcher
