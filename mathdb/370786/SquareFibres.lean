import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Ring

/-!
# Multiplicities of square residues

This module proves the finite counts in Theorem 1 of Fibres.pdf for a
given factorization. Congruences are recorded in Nat.ModEq and ZMod.
The case of denominator one uses the one-element residue ring.
-/
namespace Principia.MathDB.SquareFibres

/-- A unit coefficient and a square divisible by `t²` force divisibility by `t`. -/
theorem forced_div {t m c rhs k : ℕ}
    (hc : Nat.Coprime c (t ^ 2 * m))
    (hk : c * k ^ 2 ≡ t ^ 2 * rhs [MOD t ^ 2 * m]) : t ∣ k := by
  have hd : t ^ 2 ∣ t ^ 2 * m := ⟨m, rfl⟩
  have hmod : c * k ^ 2 ≡ t ^ 2 * rhs [MOD t ^ 2] := hk.of_dvd hd
  have hzero : t ^ 2 * rhs ≡ 0 [MOD t ^ 2] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    simpa only [mul_assoc] using (dvd_mul_right (t ^ 2) rhs)
  have hdiv : t ^ 2 ∣ c * k ^ 2 := Nat.modEq_zero_iff_dvd.mp (hmod.trans hzero)
  have hcop : Nat.Coprime (t ^ 2) c := (hc.of_dvd_right hd).symm
  have hsquare : t ^ 2 ∣ k ^ 2 := (Nat.Coprime.dvd_mul_left hcop).mp hdiv
  exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hsquare

/-- Division by the forced square factor in the congruence. -/
theorem reduce_congruence {t m c rhs j : ℕ} (ht : t ≠ 0) :
    (c * (t * j) ^ 2 ≡ t ^ 2 * rhs [MOD t ^ 2 * m]) ↔
      (c * j ^ 2 ≡ rhs [MOD m]) := by
  rw [show c * (t * j) ^ 2 = t ^ 2 * (c * j ^ 2) by ring]
  exact Nat.ModEq.mul_left_cancel_iff' (pow_ne_zero 2 ht)

private theorem lift_bound {t m : ℕ} (ht : 0 < t) (hm : 0 < m)
    (i : Fin t) (j : ZMod m) : t * (i.val * m + j.val) < t ^ 2 * m := by
  letI : NeZero m := ⟨hm.ne'⟩
  have hq : i.val * m + j.val < t * m := by
    calc
      i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left (ZMod.val_lt j) _
      _ = (i.val + 1) * m := by ring
      _ ≤ t * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.isLt)
  simpa only [pow_two, mul_assoc] using Nat.mul_lt_mul_of_pos_left hq ht

private def liftTo {t m : ℕ} (ht : 0 < t) (hm : 0 < m) :
    Fin t × ZMod m → {k : ZMod (t ^ 2 * m) // t ∣ k.val} := by
  letI : NeZero m := ⟨hm.ne'⟩
  intro p
  refine ⟨((t * (p.1.val * m + p.2.val) : ℕ) : ZMod (t ^ 2 * m)), ?_⟩
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lift_bound ht hm p.1 p.2)]
  exact ⟨_, rfl⟩

private def liftFrom {t m : ℕ} (ht : 0 < t) (hm : 0 < m) :
    {k : ZMod (t ^ 2 * m) // t ∣ k.val} → Fin t × ZMod m := by
  letI : NeZero (t ^ 2 * m) := ⟨mul_ne_zero (pow_ne_zero 2 ht.ne') hm.ne'⟩
  intro k
  let v := k.val.val / t
  have hv : v < t * m := by
    apply (Nat.div_lt_iff_lt_mul ht).mpr
    simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using (ZMod.val_lt k.val)
  have hi : v / m < t := by
    apply (Nat.div_lt_iff_lt_mul hm).mpr
    simpa [mul_comm] using hv
  exact (⟨v / m, hi⟩, (v % m : ZMod m))

private theorem liftTo_val {t m : ℕ} (ht : 0 < t) (hm : 0 < m) (p : Fin t × ZMod m) :
    (liftTo ht hm p).val.val = t * (p.1.val * m + p.2.val) := by
  change ((↑(t * (p.1.val * m + p.2.val) : ℕ) : ZMod (t ^ 2 * m))).val = _
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lift_bound ht hm p.1 p.2)]

private theorem liftFrom_to {t m : ℕ} (ht : 0 < t) (hm : 0 < m)
    (p : Fin t × ZMod m) : liftFrom ht hm (liftTo ht hm p) = p := by
  letI : NeZero m := ⟨hm.ne'⟩
  have hv : (liftTo ht hm p).val.val / t = p.1.val * m + p.2.val := by
    rw [liftTo_val, Nat.mul_div_cancel_left _ ht]
  apply Prod.ext
  · apply Fin.ext
    change ((liftTo ht hm p).val.val / t) / m = p.1.val
    rw [hv, mul_comm p.1.val m, Nat.mul_add_div hm,
      Nat.div_eq_of_lt (ZMod.val_lt p.2), add_zero]
  · change (↑(((liftTo ht hm p).val.val / t) % m) : ZMod m) = p.2
    rw [hv, mul_comm p.1.val m, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (ZMod.val_lt p.2)]
    exact ZMod.natCast_zmod_val p.2

private theorem liftTo_from {t m : ℕ} (ht : 0 < t) (hm : 0 < m)
    (k : {k : ZMod (t ^ 2 * m) // t ∣ k.val}) :
    liftTo ht hm (liftFrom ht hm k) = k := by
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero (t ^ 2 * m) := ⟨mul_ne_zero (pow_ne_zero 2 ht.ne') hm.ne'⟩
  let v := k.val.val / t
  have hrec : (v / m) * m + v % m = v := by
    simpa only [mul_comm] using (Nat.div_add_mod v m)
  have hmul : t * v = k.val.val := Nat.mul_div_cancel' k.property
  apply Subtype.ext
  apply ZMod.val_injective (t ^ 2 * m)
  rw [liftTo_val]
  change t * ((v / m) * m + (↑(v % m : ℕ) : ZMod m).val) = k.val.val
  rw [ZMod.val_natCast, Nat.mod_mod, hrec, hmul]

private def liftEquiv {t m : ℕ} (ht : 0 < t) (hm : 0 < m) :
    Fin t × ZMod m ≃ {k : ZMod (t ^ 2 * m) // t ∣ k.val} where
  toFun := liftTo ht hm
  invFun := liftFrom ht hm
  left_inv := liftFrom_to ht hm
  right_inv := liftTo_from ht hm

private theorem lift_pred_iff {t m c rhs : ℕ} (ht : 0 < t) (hm : 0 < m)
    (p : Fin t × ZMod m) :
    (c : ZMod (t ^ 2 * m)) * (liftTo ht hm p).val ^ 2 = (t ^ 2 * rhs : ZMod (t ^ 2 * m)) ↔
      (c : ZMod m) * p.2 ^ 2 = (rhs : ZMod m) := by
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero (t ^ 2 * m) := ⟨mul_ne_zero (pow_ne_zero 2 ht.ne') hm.ne'⟩
  have hj : p.1.val * m + p.2.val ≡ p.2.val [MOD m] := by
    simpa only [mul_comm] using
      (Nat.ModEq.modulus_mul_add (m := m) (a := p.1.val) (b := p.2.val))
  have hperiod :
      (c * (p.1.val * m + p.2.val) ^ 2 ≡ rhs [MOD m]) ↔
      (c * p.2.val ^ 2 ≡ rhs [MOD m]) :=
    ⟨fun h => ((hj.pow 2).mul_left c).symm.trans h,
      fun h => ((hj.pow 2).mul_left c).trans h⟩
  have hreduce :
      (c * (t * (p.1.val * m + p.2.val)) ^ 2 ≡ t ^ 2 * rhs [MOD t ^ 2 * m]) ↔
      (c * p.2.val ^ 2 ≡ rhs [MOD m]) := by
    have hcancel := Nat.ModEq.mul_left_cancel_iff'
      (a := c * (p.1.val * m + p.2.val) ^ 2) (b := rhs)
      (m := m) (c := t ^ 2) (pow_ne_zero 2 ht.ne')
    have hring : c * (t * (p.1.val * m + p.2.val)) ^ 2 =
        t ^ 2 * (c * (p.1.val * m + p.2.val) ^ 2) := by ring
    rw [hring, hcancel]
    exact hperiod
  have hcast :
      (↑(c * (t * (p.1.val * m + p.2.val)) ^ 2 : ℕ) : ZMod (t ^ 2 * m)) =
        (↑(t ^ 2 * rhs : ℕ) : ZMod (t ^ 2 * m)) ↔
      (↑(c * p.2.val ^ 2 : ℕ) : ZMod m) = (↑rhs : ZMod m) := by
    simpa only [ZMod.natCast_eq_natCast_iff] using hreduce
  simpa only [liftTo, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val] using hcast

private theorem forced_div_zmod {t m c rhs : ℕ} (ht : 0 < t) (hm : 0 < m)
    (hc : Nat.Coprime c (t ^ 2 * m)) (k : ZMod (t ^ 2 * m))
    (hk : (c : ZMod (t ^ 2 * m)) * k ^ 2 =
      (t ^ 2 * rhs : ZMod (t ^ 2 * m))) : t ∣ k.val := by
  letI : NeZero (t ^ 2 * m) := ⟨mul_ne_zero (pow_ne_zero 2 ht.ne') hm.ne'⟩
  have hcast : (↑(c * k.val ^ 2 : ℕ) : ZMod (t ^ 2 * m)) =
      (↑(t ^ 2 * rhs : ℕ) : ZMod (t ^ 2 * m)) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val] using hk
  exact forced_div hc ((ZMod.natCast_eq_natCast_iff _ _ _).mp hcast)

/-- Each root after cancellation has exactly `t` lifts to modulus `t²m`. -/
theorem lift_count {t m c rhs : ℕ} (ht : 0 < t) (hm : 0 < m)
    (hc : Nat.Coprime c (t ^ 2 * m)) :
    Nat.card {k : ZMod (t ^ 2 * m) //
      (c : ZMod (t ^ 2 * m)) * k ^ 2 = (t ^ 2 * rhs : ZMod (t ^ 2 * m))} =
      t * Nat.card {j : ZMod m // (c : ZMod m) * j ^ 2 = (rhs : ZMod m)} := by
  let P : ZMod (t ^ 2 * m) → Prop := fun k =>
    (c : ZMod (t ^ 2 * m)) * k ^ 2 = (t ^ 2 * rhs : ZMod (t ^ 2 * m))
  let Q : ZMod m → Prop := fun j => (c : ZMod m) * j ^ 2 = (rhs : ZMod m)
  let e₀ : {k : ZMod (t ^ 2 * m) // P k} ≃
      {k : {k : ZMod (t ^ 2 * m) // t ∣ k.val} // P k.val} :=
    (Equiv.subtypeSubtypeEquivSubtype (p := fun k : ZMod (t ^ 2 * m) => t ∣ k.val)
      (q := P) (fun {k} hk => forced_div_zmod ht hm hc k hk)).symm
  let e₁ : {k : {k : ZMod (t ^ 2 * m) // t ∣ k.val} // P k.val} ≃
      {p : Fin t × ZMod m // Q p.2} :=
    Equiv.subtypeEquiv (liftEquiv ht hm).symm (fun k => by
      change P k.val ↔ Q (liftFrom ht hm k).2
      simpa only [P, Q, liftTo_from ht hm k] using
        (lift_pred_iff ht hm (liftFrom ht hm k)))
  let e₂ : {p : Fin t × ZMod m // Q p.2} ≃ Fin t × {j : ZMod m // Q j} :=
    (Equiv.subtypeProdEquivSigmaSubtype (fun (_ : Fin t) (j : ZMod m) => Q j)).trans
      (Equiv.sigmaEquivProd (Fin t) {j : ZMod m // Q j})
  have hcard := Nat.card_congr (e₀.trans (e₁.trans e₂))
  simpa only [Nat.card_prod, Nat.card_fin] using hcard

private theorem crt_map {g D c : ℕ} (h : g.Coprime D) (x : ZMod (g * D)) :
    (ZMod.chineseRemainder h) ((c : ZMod (g * D)) * x ^ 2) =
      ((c : ZMod g) * ((ZMod.chineseRemainder h) x).1 ^ 2,
       (c : ZMod D) * ((ZMod.chineseRemainder h) x).2 ^ 2) := by
  ext <;> simp

private theorem crt_rhs {g D u : ℕ} (h : g.Coprime D) :
    (ZMod.chineseRemainder h) (g * u : ZMod (g * D)) =
      ((0 : ZMod g), (g * u : ZMod D)) := by
  ext <;> simp

theorem crt_pred_iff {g D c u : ℕ} (h : g.Coprime D) (x : ZMod (g * D)) :
    (c : ZMod (g * D)) * x ^ 2 = (g * u : ZMod (g * D)) ↔
      (c : ZMod g) * ((ZMod.chineseRemainder h) x).1 ^ 2 = 0 ∧
      (c : ZMod D) * ((ZMod.chineseRemainder h) x).2 ^ 2 = (g * u : ZMod D) := by
  constructor
  · intro hx
    have hy := congrArg (ZMod.chineseRemainder h) hx
    rw [crt_map, crt_rhs] at hy
    exact Prod.mk.inj hy
  · intro hx
    apply (ZMod.chineseRemainder h).injective
    rw [crt_map, crt_rhs]
    exact Prod.ext hx.1 hx.2

/-- The congruence modulo coprime `g D` splits into independent root conditions. -/
theorem crt_count {g D c u : ℕ} (h : g.Coprime D) :
    Nat.card {x : ZMod (g * D) // (c : ZMod (g * D)) * x ^ 2 = (g * u : ZMod (g * D))} =
      Nat.card {x : ZMod g // (c : ZMod g) * x ^ 2 = 0} *
      Nat.card {x : ZMod D // (c : ZMod D) * x ^ 2 = (g * u : ZMod D)} := by
  classical
  let e₁ : {x : ZMod (g * D) // (c : ZMod (g * D)) * x ^ 2 = (g * u : ZMod (g * D))} ≃
    {p : ZMod g × ZMod D // (c : ZMod g) * p.1 ^ 2 = 0 ∧
      (c : ZMod D) * p.2 ^ 2 = (g * u : ZMod D)} :=
    Equiv.subtypeEquiv (ZMod.chineseRemainder h).toEquiv (crt_pred_iff h)
  let e₂ := Equiv.subtypeProdEquivProd
    (p := fun x : ZMod g => (c : ZMod g) * x ^ 2 = 0)
    (q := fun x : ZMod D => (c : ZMod D) * x ^ 2 = (g * u : ZMod D))
  exact (Nat.card_congr (e₁.trans e₂)).trans (Nat.card_prod _ _)

/-- Unit cancellation removes `c` from the zero-root factor. -/
theorem crt_count_unit {g D c u : ℕ} (h : g.Coprime D) (hc : c.Coprime g) :
    Nat.card {x : ZMod (g * D) // (c : ZMod (g * D)) * x ^ 2 = (g * u : ZMod (g * D))} =
      Nat.card {x : ZMod g // x ^ 2 = 0} *
      Nat.card {x : ZMod D // (c : ZMod D) * x ^ 2 = (g * u : ZMod D)} := by
  classical
  rw [crt_count h]
  congr 1
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun x : ZMod g =>
    (IsUnit.mul_right_eq_zero ((ZMod.isUnit_iff_coprime c g).mpr hc)))

/-- A squarefree modulus has only the zero residue as a square root of zero. -/
theorem zero_root_card_squarefree {s : ℕ} (hs : Squarefree s) :
    Nat.card {j : ZMod s // j ^ 2 = 0} = 1 := by
  letI : NeZero s := ⟨hs.ne_zero⟩
  have hiff (j : ZMod s) : j ^ 2 = 0 ↔ j = 0 := by
    constructor
    · intro hj
      have hcast : (↑(j.val ^ 2 : ℕ) : ZMod s) = 0 := by
        simpa only [Nat.cast_pow, ZMod.natCast_zmod_val] using hj
      have hdiv : s ∣ j.val ^ 2 := (ZMod.natCast_eq_zero_iff _ _).mp hcast
      have hdiv' : s ∣ j.val := (hs.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hdiv
      have hzero : (↑j.val : ZMod s) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv'
      simpa only [ZMod.natCast_zmod_val] using hzero
    · intro hj
      simp [hj]
  calc
    Nat.card {j : ZMod s // j ^ 2 = 0} = Nat.card {j : ZMod s // j = 0} :=
      Nat.card_congr (Equiv.subtypeEquivRight hiff)
    _ = 1 := Nat.card_unique

/-- If `g = h²s` with `s` squarefree, the zero-root factor has cardinal `h`.
    No coprimality between `h` and `s` is needed. -/
theorem zero_root_card {h s : ℕ} (hh : 0 < h) (hs : Squarefree s) :
    Nat.card {j : ZMod (h ^ 2 * s) // j ^ 2 = 0} = h := by
  have hcount := lift_count (t := h) (m := s) (c := 1) (rhs := 0)
    hh (Nat.pos_of_ne_zero hs.ne_zero) (Nat.coprime_one_left _)
  have hsimpl : Nat.card {j : ZMod (h ^ 2 * s) // j ^ 2 = 0} =
      h * Nat.card {j : ZMod s // j ^ 2 = 0} := by
    simpa using hcount
  rw [zero_root_card_squarefree hs, mul_one] at hsimpl
  exact hsimpl

/-- Multiplicity of a reduced fraction after the forced square factor is removed.
    The theorem includes `D = 1`. No squarefree decomposition is assumed. -/
theorem fibre_count {t g D c u : ℕ} (ht : 0 < t) (hg : 0 < g) (hD : 0 < D)
    (hgd : g.Coprime D) (hc : c.Coprime (t ^ 2 * (g * D))) :
    Nat.card {k : ZMod (t ^ 2 * (g * D)) //
      (c : ZMod (t ^ 2 * (g * D))) * k ^ 2 =
        (t ^ 2 * (g * u) : ZMod (t ^ 2 * (g * D)))} =
      t * Nat.card {j : ZMod g // j ^ 2 = 0} *
        Nat.card {j : ZMod D //
          (c : ZMod D) * j ^ 2 = (g * u : ZMod D)} := by
  have hc' : c.Coprime (t ^ 2 * (g * D)) := by simpa only [mul_assoc] using hc
  have hcg : c.Coprime g :=
    hc.of_dvd_right ⟨t ^ 2 * D, by ring⟩
  have h₁ := lift_count (t := t) (m := g * D) (c := c) (rhs := g * u)
    ht (mul_pos hg hD) hc'
  simp only [Nat.cast_mul] at h₁
  have h₂ := crt_count_unit (g := g) (D := D) (c := c) (u := u) hgd hcg
  simpa only [mul_assoc] using h₁.trans (congrArg (t * ·) h₂)

/-- The zero-root factor is `h` when `g = h²s` with squarefree `s`. -/
theorem fibre_count_squarefree {t h s D c u : ℕ}
    (ht : 0 < t) (hh : 0 < h) (hs : Squarefree s) (hD : 0 < D)
    (hgd : (h ^ 2 * s).Coprime D)
    (hc : c.Coprime (t ^ 2 * ((h ^ 2 * s) * D))) :
    Nat.card {k : ZMod (t ^ 2 * ((h ^ 2 * s) * D)) //
      (c : ZMod (t ^ 2 * ((h ^ 2 * s) * D))) * k ^ 2 =
        (t ^ 2 * ((h ^ 2 * s) * u) : ZMod (t ^ 2 * ((h ^ 2 * s) * D)))} =
      t * h * Nat.card {j : ZMod D //
        (c : ZMod D) * j ^ 2 = ((h ^ 2 * s) * u : ZMod D)} := by
  have h := fibre_count (t := t) (g := h ^ 2 * s) (D := D) (c := c) (u := u)
    ht (mul_pos (pow_pos hh _) (Nat.pos_of_ne_zero hs.ne_zero)) hD hgd hc
  rw [zero_root_card hh hs] at h
  simpa only [Nat.cast_mul, Nat.cast_pow, mul_assoc] using h

/-- At denominator one the unique reduced numerator is zero. -/
theorem fibre_count_denominator_one {t h s c : ℕ}
    (ht : 0 < t) (hh : 0 < h) (hs : Squarefree s)
    (hc : c.Coprime (t ^ 2 * (h ^ 2 * s))) :
    Nat.card {k : ZMod (t ^ 2 * (h ^ 2 * s)) //
      (c : ZMod (t ^ 2 * (h ^ 2 * s))) * k ^ 2 = 0} = t * h := by
  have hroot : Nat.card {j : ZMod 1 //
      (c : ZMod 1) * j ^ 2 = ((h ^ 2 * s) * 0 : ZMod 1)} = 1 := by
    haveI : Nonempty {j : ZMod 1 //
        (c : ZMod 1) * j ^ 2 = ((h ^ 2 * s) * 0 : ZMod 1)} :=
      ⟨⟨0, by simp⟩⟩
    exact Nat.card_unique
  have h := fibre_count_squarefree (t := t) (h := h) (s := s)
    (D := 1) (c := c) (u := 0) ht hh hs (by decide)
    (Nat.coprime_one_right _) (by simpa using hc)
  simp only [Nat.cast_zero, mul_zero] at h hroot
  rw [hroot, mul_one] at h
  simpa using h

/-- An odd local exponent at a prime of the denominator makes the fibre empty.
    This version isolates the square part `t²`; no coprimality of `t` and `p` is needed. -/
theorem no_fibre_odd_factor {t p v D c u k : ℕ}
    (ht : 0 < t) (hp : p.Prime) (hpD : p ∣ D)
    (hpv : ¬ p ∣ v) (hpu : ¬ p ∣ u)
    (hc : c.Coprime (t ^ 2 * (p * v * D)))
    (hk : c * k ^ 2 ≡ t ^ 2 * (p * v * u) [MOD t ^ 2 * (p * v * D)]) : False := by
  obtain ⟨j, rfl⟩ := forced_div hc hk
  have hred : c * j ^ 2 ≡ p * v * u [MOD p * v * D] :=
    (reduce_congruence (t := t) (m := p * v * D) (c := c)
      (rhs := p * v * u) ht.ne').mp hk
  have hpm : p ∣ p * v * D := ⟨v * D, by ring⟩
  have hpN : p ∣ t ^ 2 * (p * v * D) := ⟨t ^ 2 * v * D, by ring⟩
  have hcop : p.Coprime c := (hc.of_dvd_right hpN).symm
  have hzero : p * v * u ≡ 0 [MOD p] :=
    Nat.modEq_zero_iff_dvd.mpr ⟨v * u, by ring⟩
  have hleft : p ∣ c * j ^ 2 :=
    Nat.modEq_zero_iff_dvd.mp ((hred.of_dvd hpm).trans hzero)
  have hj2 : p ∣ j ^ 2 := (Nat.Coprime.dvd_mul_left hcop).mp hleft
  obtain ⟨w, rfl⟩ := hp.dvd_of_dvd_pow hj2
  have hp2m : p ^ 2 ∣ p * v * D := by
    obtain ⟨d, rfl⟩ := hpD
    exact ⟨v * d, by ring⟩
  have hp2left : p ^ 2 ∣ c * (p * w) ^ 2 := ⟨c * w ^ 2, by ring⟩
  have hp2right : p ^ 2 ∣ p * v * u :=
    Nat.modEq_zero_iff_dvd.mp
      ((hred.of_dvd hp2m).symm.trans (Nat.modEq_zero_iff_dvd.mpr hp2left))
  have hpvu : p ∣ v * u := by
    apply (Nat.mul_dvd_mul_iff_left hp.pos).mp
    simpa only [pow_two, mul_assoc] using hp2right
  exact (hp.dvd_mul.mp hpvu).elim hpv hpu

/-- The valuation form: `q = p^(2i+1)v` with `p ∤ vu` has no occurrence
    when `p ∣ D`, provided `c` is a unit modulo `qD`. -/
theorem no_fibre_odd_power {p i v D c u k : ℕ}
    (hp : p.Prime) (hpD : p ∣ D) (hpv : ¬ p ∣ v) (hpu : ¬ p ∣ u)
    (hc : c.Coprime (p ^ (2 * i + 1) * v * D))
    (hk : c * k ^ 2 ≡ p ^ (2 * i + 1) * v * u
      [MOD p ^ (2 * i + 1) * v * D]) : False := by
  have hpow : p ^ (2 * i + 1) = (p ^ i) ^ 2 * p := by
    have hi : 2 * i + 1 = i + i + 1 := by omega
    rw [hi, pow_succ, pow_add, pow_two]
  have hN : p ^ (2 * i + 1) * v * D = (p ^ i) ^ 2 * (p * v * D) := by
    rw [hpow]
    ring
  have hq : p ^ (2 * i + 1) * v * u = (p ^ i) ^ 2 * (p * v * u) := by
    rw [hpow]
    ring
  rw [hN] at hc
  rw [hq, hN] at hk
  exact no_fibre_odd_factor (t := p ^ i) (p := p) (v := v) (D := D)
    (c := c) (u := u) (k := k) (pow_pos hp.pos _) hp hpD hpv hpu hc hk

/-- The empty fibre is stated as a cardinality of residue classes. -/
theorem no_fibre_odd_power_card {p i v D c u : ℕ}
    (hp : p.Prime) (hD : 0 < D) (hpD : p ∣ D)
    (hpv : ¬ p ∣ v) (hpu : ¬ p ∣ u)
    (hc : c.Coprime (p ^ (2 * i + 1) * v * D)) :
    Nat.card {k : ZMod (p ^ (2 * i + 1) * v * D) //
      (c : ZMod (p ^ (2 * i + 1) * v * D)) * k ^ 2 =
        (p ^ (2 * i + 1) * v * u : ZMod (p ^ (2 * i + 1) * v * D))} = 0 := by
  have hv : v ≠ 0 := by
    intro h
    subst v
    exact hpv (dvd_zero p)
  letI : NeZero (p ^ (2 * i + 1) * v * D) :=
    ⟨mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hv) hD.ne'⟩
  haveI : IsEmpty {k : ZMod (p ^ (2 * i + 1) * v * D) //
      (c : ZMod (p ^ (2 * i + 1) * v * D)) * k ^ 2 =
        (p ^ (2 * i + 1) * v * u : ZMod (p ^ (2 * i + 1) * v * D))} := by
    constructor
    intro k
    have heq : (↑(c * k.val.val ^ 2 : ℕ) : ZMod (p ^ (2 * i + 1) * v * D)) =
        (↑(p ^ (2 * i + 1) * v * u : ℕ) : ZMod (p ^ (2 * i + 1) * v * D)) := by
      simpa only [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val] using k.property
    exact no_fibre_odd_power hp hpD hpv hpu hc
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp heq)
  exact Nat.card_of_isEmpty

end Principia.MathDB.SquareFibres
