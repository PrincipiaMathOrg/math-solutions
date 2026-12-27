import GarciaClass

namespace Principia.MathDB.Problem357173
open SquareResidue

private theorem form_eval_ge_a {D : ℤ} (f : PrimitivePositiveForm D)
    (hb : f.b = 1) (hc : f.a ≤ f.c) (v : Fin 2 → ℤ) (hv : v ≠ 0) :
    f.a ≤ f.eval v := by
  let x := v 0
  let y := v 1
  have ha : 1 ≤ f.a := by
    have hp := f.positive
    omega
  have hsqx : 0 ≤ x ^ 2 := sq_nonneg x
  have hsqy : 0 ≤ y ^ 2 := sq_nonneg y
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by
      intro hy
      apply hv
      funext i
      fin_cases i <;> simp [x, y, hx, hy]
    have hy2 : 1 ≤ y ^ 2 := by
      rcases lt_or_gt_of_ne hy with hlt | hgt
      · have : y ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ y := by omega
        nlinarith
    change f.a ≤ f.a * x ^ 2 + f.b * x * y + f.c * y ^ 2
    rw [hx]
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_add]
    nlinarith [mul_nonneg (show 0 ≤ f.c by omega) (show 0 ≤ y ^ 2 - 1 by omega)]
  have hx2 : 1 ≤ x ^ 2 := by
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have : x ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ x := by omega
      nlinarith
  have hbase : 1 ≤ x ^ 2 + x * y + y ^ 2 := by
    by_cases hy : y = 0
    · simpa only [hy, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] using hx2
    · have hy2 : 1 ≤ y ^ 2 := by
        rcases lt_or_gt_of_ne hy with hlt | hgt
        · have : y ≤ -1 := by omega
          nlinarith
        · have : 1 ≤ y := by omega
          nlinarith
      have hs : 0 ≤ (2*x+y)^2 := sq_nonneg _
      nlinarith
  change f.a ≤ f.a * x ^ 2 + f.b * x * y + f.c * y ^ 2
  rw [hb]
  nlinarith [mul_nonneg (show 0 ≤ f.a-1 by omega) (show 0 ≤ x ^ 2 - 1 by omega),
    mul_nonneg (show 0 ≤ f.c-1 by omega) hsqy]

private theorem form_a_le_of_properChange {D : ℤ} (f g : PrimitivePositiveForm D)
    (hgb : g.b = 1) (hgc : g.a ≤ g.c) (h : properChange f g) : g.a ≤ f.a := by
  obtain ⟨A, hA⟩ := h
  let e : Fin 2 → ℤ := ![1, 0]
  let w : Fin 2 → ℤ := (A : Matrix (Fin 2) (Fin 2) ℤ).mulVec e
  have he : f.eval e = f.a := by simp [e, PrimitivePositiveForm.eval]
  have hw : w ≠ 0 := by
    intro hw
    have hzero := hA e
    rw [he, show (A : Matrix (Fin 2) (Fin 2) ℤ).mulVec e = 0 from hw] at hzero
    simp [PrimitivePositiveForm.eval] at hzero
    have hp := f.positive
    omega
  have hmin := form_eval_ge_a g hgb hgc w hw
  simpa only [w, ← hA e, he] using hmin

private theorem form_a_eq_of_properChange {D : ℤ} (f g : PrimitivePositiveForm D)
    (hfb : f.b = 1) (hfc : f.a ≤ f.c)
    (hgb : g.b = 1) (hgc : g.a ≤ g.c) (h : properChange f g) :
    f.a = g.a := by
  have hgf := form_a_le_of_properChange f g hgb hgc h
  have hfg := form_a_le_of_properChange g f hfb hfc (properChange_symm h)
  omega

private def growthForm (J t : ℕ) (i : Fin J) :
    PrimitivePositiveForm (1 - 4 * ((3 ^ (2*J) * t : ℕ) : ℤ)) where
  a := (3 ^ i.val : ℕ)
  b := 1
  c := (3 ^ (2*J-i.val) * t : ℕ)
  positive := by positivity
  discriminant := by
    have hi : i.val ≤ 2*J := by
      have hh := i.isLt
      omega
    have hpow : 3 ^ i.val * 3 ^ (2*J-i.val) = 3 ^ (2*J) := by
      rw [← pow_add, Nat.add_sub_of_le hi]
    calc
      (1:ℤ)^2 - 4 * ((3 ^ i.val : ℕ) : ℤ) * ((3 ^ (2*J-i.val) * t : ℕ) : ℤ) =
          1 - 4 * (((3 ^ i.val * 3 ^ (2*J-i.val)) * t : ℕ) : ℤ) := by
            push_cast
            ring
      _ = 1 - 4 * ((3 ^ (2*J) * t : ℕ) : ℤ) := by rw [hpow]
  primitive := by simp

private theorem growthForm_reduced (J t : ℕ) (ht : 0 < t) (i : Fin J) :
    (growthForm J t i).a ≤ (growthForm J t i).c := by
  have hi : i.val ≤ 2*J-i.val := by
    have hh := i.isLt
    omega
  have hp : 3 ^ i.val ≤ 3 ^ (2*J-i.val) :=
    Nat.pow_le_pow_right (by decide) hi
  have hpt : 3 ^ (2*J-i.val) ≤ 3 ^ (2*J-i.val) * t := by
    have ht1 : 1 ≤ t := by omega
    simpa using Nat.mul_le_mul_left (3 ^ (2*J-i.val)) ht1
  change ((3 ^ i.val : ℕ) : ℤ) ≤ ((3 ^ (2*J-i.val) * t : ℕ) : ℤ)
  exact_mod_cast hp.trans hpt

private theorem growth_class_number_lower (J t : ℕ) (ht : 0 < t) :
    J ≤ orderClassNumber (1 - 4 * ((3 ^ (2*J) * t : ℕ) : ℤ)) := by
  let D : ℤ := 1 - 4 * ((3 ^ (2*J) * t : ℕ) : ℤ)
  have hN : 0 < 3 ^ (2*J) * t := Nat.mul_pos (by positivity) ht
  have hN' : (1:ℤ) ≤ ((3 ^ (2*J) * t : ℕ) : ℤ) := by exact_mod_cast hN
  have hD : D < 0 := by
    dsimp [D]
    push_cast at hN' ⊢
    omega
  let _ : Finite (FormClass D) := finite_FormClass D hD
  let cl : Fin J → FormClass D := fun i =>
    Quotient.mk (Relation.EqvGen.setoid properChange) (growthForm J t i)
  have hinj : Function.Injective cl := by
    intro i j hij
    have heq : properChange (growthForm J t i) (growthForm J t j) :=
      (properChange_eqvGen_iff _ _).mp (Quotient.exact hij)
    have ha := form_a_eq_of_properChange (growthForm J t i) (growthForm J t j)
      rfl (growthForm_reduced J t ht i) rfl (growthForm_reduced J t ht j) heq
    have hp : 3 ^ i.val = 3 ^ j.val := by
      change ((3 ^ i.val : ℕ) : ℤ) = ((3 ^ j.val : ℕ) : ℤ) at ha
      exact_mod_cast ha
    exact Fin.ext (Nat.pow_right_injective (by decide : 2 ≤ 3) hp)
  have hcard := Nat.card_le_card_of_injective cl hinj
  simpa only [Nat.card_fin, orderClassNumber] using hcard

private theorem classSum_ge_ratio (p : ℕ) (hp : 0 < p) (h4 : p % 4 = 3) :
    classRatio (-(p : ℤ)) ≤ classSum p := by
  have hmem : p ∈ discriminantDivisors p := by
    have hp0 : p ≠ 0 := by omega
    simp [discriminantDivisors, isNegativeDiscriminantAbs, hp, hp0, h4]
  unfold classSum
  exact Finset.single_le_sum (f := fun c : ℕ => classRatio (-(c : ℤ)))
    (fun c _ => by unfold classRatio; positivity) hmem

private theorem classRatio_ge_of_class_number (D : ℤ) (J k : ℕ)
    (hJ : J ≤ orderClassNumber D) (hk : 6*k ≤ J) :
    (k : ℝ) ≤ classRatio D := by
  have hc : (6*k : ℕ) ≤ orderClassNumber D := hk.trans hJ
  have hc' : (6:ℝ)*(k:ℝ) ≤ (orderClassNumber D : ℝ) := by
    exact_mod_cast hc
  have hwpos : (0:ℝ) < (orderUnitCount D : ℝ) := by
    unfold orderUnitCount
    split_ifs <;> norm_num
  have hwle : (orderUnitCount D : ℝ) ≤ 6 := by
    unfold orderUnitCount
    split_ifs <;> norm_num
  unfold classRatio
  apply (le_div_iff₀ hwpos).2
  nlinarith [mul_nonneg (show (0:ℝ) ≤ k by positivity) (show (0:ℝ) ≤ 6 - orderUnitCount D by linarith)]

private theorem growth_residue_coprime (r J : ℕ) (hJ : 0 < J) :
    (4*(r+4)*3^(2*J)-1).Coprime (16*3^(2*J)) := by
  let P := 3^(2*J)
  let A := 4*(r+4)*P-1
  have hPpos : 0 < P := by dsimp [P]; positivity
  have hA : A+1 = 4*((r+4)*P) := by
    dsimp [A]
    have hs : 0 < 4*(r+4)*P := by positivity
    simp only [mul_assoc] at hs ⊢
    omega
  have hP3 : 3 ∣ P := by
    dsimp [P]
    exact dvd_pow_self 3 (by omega)
  have hA3 : 3 ∣ A+1 := by
    obtain ⟨u, hu⟩ := hP3
    refine ⟨4*(r+4)*u, ?_⟩
    rw [hA, hu]
    ring
  have hnot2 : ¬ 2 ∣ A := by
    rintro ⟨u, hu⟩
    omega
  have hnot3 : ¬ 3 ∣ A := by
    rintro ⟨u, hu⟩
    obtain ⟨v, hv⟩ := hA3
    omega
  have hcop2 : A.Coprime (2^4) :=
    Nat.Prime.coprime_pow_of_not_dvd (by decide : Nat.Prime 2) hnot2
  have hcop3 : A.Coprime P := by
    dsimp [P]
    exact Nat.Prime.coprime_pow_of_not_dvd (by decide : Nat.Prime 3) hnot3
  change A.Coprime ((2^4)*P)
  exact Nat.coprime_mul_iff_right.mpr ⟨hcop2, hcop3⟩

theorem arbitrarily_large_classSum (r k B : ℕ) (hr : r < 4) :
    ∃ n : ℕ, B ≤ n ∧ 4 ≤ n ∧ n % 4 = r ∧
      Nat.Prime (4*n-1) ∧ (k : ℝ) ≤ classSum (4*n-1) := by
  let J := 6*k+2
  let P := 3^(2*J)
  let A := 4*(r+4)*P-1
  let M := 16*P
  have hJ : 0 < J := by dsimp [J]; omega
  have hPpos : 0 < P := by dsimp [P]; positivity
  have hA : A+1 = 4*((r+4)*P) := by
    dsimp [A]
    have hs : 0 < 4*(r+4)*P := by positivity
    simp only [mul_assoc] at hs ⊢
    omega
  have hM : M ≠ 0 := by dsimp [M]; positivity
  have hcop : A.Coprime M := growth_residue_coprime r J hJ
  obtain ⟨q, hqbig, hqprime, hqmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (4*(B+4)+A) hM hcop
  have hqA : A ≤ q := by omega
  obtain ⟨u, hqu⟩ := (Nat.modEq_iff_exists_eq_add hqA).mp hqmod.symm
  let t := r+4+4*u
  let n := P*t
  have ht : 0 < t := by dsimp [t]; omega
  have hrel : q+1 = 4*n := by
    calc
      q+1 = (A+M*u)+1 := by rw [hqu]
      _ = (A+1)+M*u := by omega
      _ = 4*n := by rw [hA]; dsimp [M,n,t]; ring
  have hnB : B ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  have hP4 : P % 4 = 1 := by
    dsimp [P]
    rw [pow_mul]
    norm_num [Nat.pow_mod]
  have hnmod : n % 4 = r := by
    dsimp [n]
    rw [Nat.mul_mod, hP4]
    dsimp [t]
    omega
  have hqn : 4*n-1 = q := by omega
  have hrelZ : (q:ℤ)+1 = 4*(n:ℤ) := by exact_mod_cast hrel
  have hD : -(q:ℤ) = 1 - 4*(n:ℤ) := by omega
  have hclass : J ≤ orderClassNumber (-(q:ℤ)) := by
    rw [hD]
    exact growth_class_number_lower J t ht
  have h6 : 6*k ≤ J := by dsimp [J]; omega
  have hratio : (k:ℝ) ≤ classRatio (-(q:ℤ)) :=
    classRatio_ge_of_class_number _ J k hclass h6
  have hqpos : 0 < q := by omega
  have hq4 : q % 4 = 3 := by omega
  have hsum : (k:ℝ) ≤ classSum q :=
    hratio.trans (classSum_ge_ratio q hqpos hq4)
  refine ⟨n, hnB, hn4, hnmod, ?_, ?_⟩
  · rw [hqn]
    exact hqprime
  · rw [hqn]
    exact hsum

end Principia.MathDB.Problem357173
