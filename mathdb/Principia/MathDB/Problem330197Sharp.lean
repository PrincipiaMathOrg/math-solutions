/-
Sharp bounds for Polanco's Beatty logarithm error (MathDB 330197 and 330198).

This file uses the original definitions of E, R, Identity and Conjecture1.
The finite interchange follows the Principia write-up for 330197. The sharp
majorant, limiting argument and complementary example are in the accompanying
note at mathdb/330197-330198/Beatty.pdf. The proofs are AI-assisted.

The main theorem is Principia.MathDB.P330197.beatty_optimal.
-/
import Principia.MathDB.Problem330197
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Normed.Group.Tannery

set_option autoImplicit false

open Filter Finset
open scoped Topology

namespace Principia.MathDB.P330197

private noncomputable def count (a : ℝ) (n : ℕ) : ℕ := ⌊((n + 1 : ℕ) : ℝ) / a⌋₊
private noncomputable def place (a : ℝ) (m : ℕ) : ℕ := ⌊a * m⌋₊
private noncomputable def weight (n : ℕ) : ℝ := 1 / ((n : ℝ) * (n + 1))
private noncomputable def seriesTerm (a : ℝ) (n : ℕ) : ℝ :=
  a * Int.fract ((n + 1) / a) * weight n

private lemma count_le (a : ℝ) (ha : 1 < a) (n : ℕ) : count a n ≤ n := by
  unfold count
  have hp : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / a := by positivity
  have hf := Nat.floor_le hp
  have hd : ((n + 1 : ℕ) : ℝ) / a < (n + 1 : ℕ) := by
    apply (div_lt_iff₀ (by positivity)).2
    have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    nlinarith
  have hh : ⌊((n + 1 : ℕ) : ℝ) / a⌋₊ < n + 1 := by exact_mod_cast (lt_of_le_of_lt hf hd)
  omega

private lemma count_mono (a : ℝ) (ha : 0 < a) {n N : ℕ} (hn : n ≤ N) :
    count a n ≤ count a N := by
  unfold count
  apply Nat.floor_mono
  apply div_le_div_of_nonneg_right _ ha.le
  exact_mod_cast Nat.succ_le_succ hn

private lemma place_pos (a : ℝ) (ha : 1 < a) {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ place a m := by
  unfold place
  apply (Nat.le_floor_iff (by positivity)).2
  have hmr : ((1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
  have hh := mul_le_mul_of_nonneg_right ha.le (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  exact le_trans hmr (by simpa only [one_mul] using hh)

private lemma place_real (a : ℝ) (ha : 1 < a) {m : ℕ} (hm : 1 ≤ m) :
    (place a m : ℝ) = (⌊a * m⌋ : ℝ) := by
  have hpos : (0 : ℤ) ≤ ⌊a * m⌋ := by
    rw [Int.floor_nonneg]
    positivity
  change (⌊a * m⌋₊ : ℝ) = (⌊a * m⌋ : ℝ)
  rw [← Int.floor_toNat]
  exact_mod_cast Int.toNat_of_nonneg hpos

private lemma count_place (a : ℝ) (ha : 1 < a) (hia : Irrational a)
    {m n : ℕ} (hm : 1 ≤ m) :
    m ≤ count a n ↔ place a m ≤ n := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hnot : a * (m : ℝ) ≠ (n + 1 : ℕ) := by
    intro heq
    have hi : Irrational (a * m) := hia.mul_natCast (by omega)
    exact hi.ne_int (n + 1 : ℤ) (by exact_mod_cast heq)
  constructor
  · intro h
    have hc : (m : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / a :=
      (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / a)).1 h
    have ham : a * m < (n + 1 : ℕ) := by
      have hle : a * m ≤ (n + 1 : ℕ) := by
        have hh : (m : ℝ) * a ≤ ((n + 1 : ℕ) : ℝ) :=
          (le_div_iff₀ (lt_trans zero_lt_one ha)).mp hc
        nlinarith [hh]
      exact lt_of_le_of_ne hle hnot
    have hf : (⌊a * m⌋ : ℤ) < (n + 1 : ℕ) :=
      Int.floor_lt.mpr (by exact_mod_cast ham)
    have hpn : place a m = (⌊a * m⌋ : ℤ).toNat := (Int.floor_toNat _).symm
    rw [hpn]
    have hf' : (⌊a * m⌋ : ℤ) ≤ (n : ℤ) := by omega
    exact Int.toNat_le_toNat hf'
  · intro h
    have hpos : (0 : ℤ) ≤ ⌊a * m⌋ := by
      rw [Int.floor_nonneg]
      positivity
    have hf : (⌊a * m⌋ : ℤ) ≤ (n : ℤ) := by
      have hp : place a m = (⌊a * m⌋ : ℤ).toNat := (Int.floor_toNat _).symm
      rw [hp] at h
      omega
    have ham : a * m < (n + 1 : ℕ) := by
      have hlt := Int.lt_floor_add_one (a * m)
      have hfr : (⌊a * m⌋ : ℝ) ≤ n := by exact_mod_cast hf
      push_cast at hlt ⊢
      linarith
    apply (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / a)).2
    exact (le_div_iff₀ (lt_trans zero_lt_one ha)).2 (by nlinarith)

private lemma harmonic_sum (N : ℕ) :
    (harmonic N : ℝ) = ∑ n ∈ Icc 1 N, (1 : ℝ) / n := by
  induction N with
  | zero => simp [harmonic_zero]
  | succ N ih =>
      rw [harmonic_succ, Rat.cast_add, ih, Finset.sum_Icc_succ_top (by omega)]
      simp

private lemma count_indicator (k M : ℕ) (hk : k ≤ M) :
    (∑ m ∈ Icc 1 M, if m ≤ k then (1 : ℝ) else 0) = k := by
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero]
  have hf : (Icc 1 M).filter (fun m => m ≤ k) = Icc 1 k := by
    ext m
    simp only [mem_filter, mem_Icc]
    omega
  rw [hf, Finset.sum_const, Nat.card_Icc]
  simp

private lemma weighted_count (a : ℝ) (ha : 0 < a) {n N : ℕ} (hn : n ≤ N) :
    ((count a n : ℝ) * weight n) =
      ∑ m ∈ Icc 1 (count a N), if m ≤ count a n then weight n else 0 := by
  have hc := count_indicator (count a n) (count a N) (count_mono a ha hn)
  calc
    (count a n : ℝ) * weight n =
        (∑ m ∈ Icc 1 (count a N), if m ≤ count a n then (1 : ℝ) else 0) * weight n := by rw [hc]
    _ = ∑ m ∈ Icc 1 (count a N), if m ≤ count a n then weight n else 0 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m hm
      split_ifs <;> ring

private lemma reciprocal_tel (j N : ℕ) (hj : 1 ≤ j) (hjN : j ≤ N) :
    (∑ n ∈ Icc j N, weight n) = 1 / (j : ℝ) - 1 / (N + 1 : ℕ) := by
  induction N, hjN using Nat.le_induction with
  | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, weight]
      have hjr : (j : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hj)
      push_cast
      field_simp
      ring
  | succ N hjN ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      unfold weight
      have hN : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hN' : ((N + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring

private lemma floor_sum (a : ℝ) (ha : 1 < a) (hia : Irrational a) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (count a n : ℝ) * weight n) =
      ∑ m ∈ Icc 1 (count a N),
        (1 / (place a m : ℝ) - 1 / (N + 1 : ℕ)) := by
  calc
    (∑ n ∈ Icc 1 N, (count a n : ℝ) * weight n) =
        ∑ n ∈ Icc 1 N, ∑ m ∈ Icc 1 (count a N),
          if m ≤ count a n then weight n else 0 := by
            apply Finset.sum_congr rfl
            intro n hn
            exact weighted_count a (lt_trans zero_lt_one ha) (Finset.mem_Icc.mp hn).2
    _ = ∑ m ∈ Icc 1 (count a N), ∑ n ∈ Icc 1 N,
          if m ≤ count a n then weight n else 0 := Finset.sum_comm
    _ = ∑ m ∈ Icc 1 (count a N),
          (1 / (place a m : ℝ) - 1 / (N + 1 : ℕ)) := by
            apply Finset.sum_congr rfl
            intro m hm
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have hmM : m ≤ count a N := (Finset.mem_Icc.mp hm).2
            have hpN : place a m ≤ N := (count_place a ha hia hm1).mp hmM
            rw [Finset.sum_ite]
            simp only [Finset.sum_const_zero, add_zero]
            have hf : (Icc 1 N).filter (fun n => m ≤ count a n) =
                Icc (place a m) N := by
              ext n
              simp only [mem_filter, mem_Icc]
              constructor
              · intro h
                exact ⟨(count_place a ha hia hm1).mp h.2, h.1.2⟩
              · intro h
                exact ⟨⟨le_trans (place_pos a ha hm1) h.1, h.2⟩,
                  (count_place a ha hia hm1).mpr h.1⟩
            rw [hf]
            exact reciprocal_tel (place a m) N (place_pos a ha hm1) hpN

private lemma count_real (a : ℝ) (ha : 1 < a) (n : ℕ) :
    (count a n : ℝ) = (⌊((n + 1 : ℕ) : ℝ) / a⌋ : ℝ) := by
  have hp : (0 : ℤ) ≤ ⌊((n + 1 : ℕ) : ℝ) / a⌋ := by
    rw [Int.floor_nonneg]
    positivity
  change (⌊((n + 1 : ℕ) : ℝ) / a⌋₊ : ℝ) = _
  rw [← Int.floor_toNat]
  exact_mod_cast Int.toNat_of_nonneg hp

private lemma seriesTerm_eq (a : ℝ) (ha : 1 < a) {n : ℕ} (hn : 1 ≤ n) :
    seriesTerm a n = 1 / (n : ℝ) - a * (count a n : ℝ) * weight n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have ha0 : a ≠ 0 := ne_of_gt (lt_trans zero_lt_one ha)
  have hc := count_real a ha n
  simp only [Nat.cast_add, Nat.cast_one] at hc
  rw [seriesTerm, weight, fract_eq_sub]
  rw [← hc]
  field_simp

private lemma sum_one_range (f : ℕ → ℝ) (h0 : f 0 = 0) (N : ℕ) :
    (∑ n ∈ Icc 1 N, f n) = ∑ n ∈ range (N + 1), f n := by
  induction N with
  | zero => simp [h0]
  | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

private lemma finite_identity (a : ℝ) (ha : 1 < a) (hia : Irrational a) (N : ℕ) :
    (∑ n ∈ Icc 1 N, seriesTerm a n) =
      (harmonic N : ℝ) - (harmonic (count a N) : ℝ) -
        (∑ m ∈ Icc 1 (count a N), term a m) +
          a * (count a N : ℝ) / (N + 1 : ℕ) := by
  let M := count a N
  have hleft : (∑ n ∈ Icc 1 N, seriesTerm a n) =
      (harmonic N : ℝ) - a * (∑ n ∈ Icc 1 N, (count a n : ℝ) * weight n) := by
    calc
      (∑ n ∈ Icc 1 N, seriesTerm a n) =
          ∑ n ∈ Icc 1 N, (1 / (n : ℝ) - a * (count a n : ℝ) * weight n) := by
            apply Finset.sum_congr rfl
            intro n hn
            exact seriesTerm_eq a ha (Finset.mem_Icc.mp hn).1
      _ = (harmonic N : ℝ) - a * (∑ n ∈ Icc 1 N, (count a n : ℝ) * weight n) := by
            rw [Finset.sum_sub_distrib]
            have hs : (∑ n ∈ Icc 1 N, a * (count a n : ℝ) * weight n) =
                a * (∑ n ∈ Icc 1 N, (count a n : ℝ) * weight n) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro n hn
              ring
            rw [hs, harmonic_sum]
  have hright : a * (∑ m ∈ Icc 1 M,
        (1 / (place a m : ℝ) - 1 / (N + 1 : ℕ))) =
      (∑ m ∈ Icc 1 M, term a m) + (harmonic M : ℝ) -
        a * (M : ℝ) / (N + 1 : ℕ) := by
    calc
      a * (∑ m ∈ Icc 1 M, (1 / (place a m : ℝ) - 1 / (N + 1 : ℕ))) =
          ∑ m ∈ Icc 1 M, (term a m + 1 / (m : ℝ) - a / (N + 1 : ℕ)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro m hm
            rw [term, place_real a ha (Finset.mem_Icc.mp hm).1]
            ring
      _ = (∑ m ∈ Icc 1 M, term a m) + (harmonic M : ℝ) -
          a * (M : ℝ) / (N + 1 : ℕ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← harmonic_sum,
              Finset.sum_const, Nat.card_Icc]
            simp only [Nat.add_sub_cancel_right, nsmul_eq_mul]
            ring
  rw [hleft, floor_sum a ha hia N]
  dsimp [M] at hright ⊢
  linarith [hright]

private lemma count_tendsto (a : ℝ) (ha : 1 < a) :
    Tendsto (count a) atTop atTop := by
  have hs : Tendsto (fun N : ℕ => (((N + 1 : ℕ) : ℝ))) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
  have hx := hs.atTop_div_const (lt_trans zero_lt_one ha)
  change Tendsto (fun n : ℕ => ⌊(((n + 1 : ℕ) : ℝ) / a)⌋₊) atTop atTop
  simpa only [Function.comp_def] using (tendsto_nat_floor_atTop (α := ℝ)).comp hx

private lemma count_ratio_zero (a : ℝ) (ha : 1 < a) :
    Tendsto (fun N : ℕ => (count a N : ℝ) / (N + 1 : ℕ))
      atTop (𝓝 (1 / a)) := by
  have hs : Tendsto (fun N : ℕ => (((N + 1 : ℕ) : ℝ))) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
  have hx := hs.atTop_div_const (lt_trans zero_lt_one ha)
  have hf : Tendsto (fun N : ℕ => ((count a N : ℝ) /
        (((N + 1 : ℕ) : ℝ) / a))) atTop (𝓝 (1 : ℝ)) := by
    change Tendsto (fun N : ℕ => ((⌊(((N + 1 : ℕ) : ℝ) / a)⌋₊ : ℝ) /
      (((N + 1 : ℕ) : ℝ) / a))) atTop (𝓝 (1 : ℝ))
    simpa only [Function.comp_def] using (tendsto_nat_floor_div_atTop (R := ℝ)).comp hx
  convert hf.div_const a using 1
  · ext N
    have hn : (((N + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    field_simp

private lemma count_ratio (a : ℝ) (ha : 1 < a) :
    Tendsto (fun N : ℕ => ((count a N + 1 : ℕ) : ℝ) / (N + 1 : ℕ))
      atTop (𝓝 (1 / a)) := by
  have hs : Tendsto (fun N : ℕ => (((N + 1 : ℕ) : ℝ))) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
  have hsmall : Tendsto (fun N : ℕ => 1 / (((N + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    convert hs.inv_tendsto_atTop using 1
    ext N
    simp [one_div]
  have hadd := (count_ratio_zero a ha).add hsmall
  convert hadd using 1
  · ext N
    push_cast
    have hn : (((N + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    field_simp
  · simp

private lemma harmonic_gap_tendsto (a : ℝ) (ha : 1 < a) :
    Tendsto (fun N : ℕ => (harmonic N : ℝ) - (harmonic (count a N) : ℝ))
      atTop (𝓝 (Real.log a)) := by
  have hbase := Real.tendsto_harmonic_sub_log_add_one
  have hbaseM := hbase.comp (count_tendsto a ha)
  have hratio := count_ratio a ha
  have hlog : Tendsto (fun N : ℕ =>
      Real.log (((count a N + 1 : ℕ) : ℝ) / (N + 1 : ℕ)))
      atTop (𝓝 (Real.log (1 / a))) := hratio.log (by positivity)
  have hlim := (hbase.sub hbaseM).sub hlog
  convert hlim using 1
  · ext N
    dsimp
    have hM : (((count a N + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hN : (((N + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    rw [Real.log_div hM hN]
    push_cast
    ring
  · rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (ne_of_gt (lt_trans zero_lt_one ha))]
    simp

private lemma seriesTerm_nonneg (a : ℝ) (ha : 1 < a) (n : ℕ) :
    0 ≤ seriesTerm a n := by
  unfold seriesTerm weight
  exact mul_nonneg (mul_nonneg (le_of_lt (lt_trans zero_lt_one ha))
    (Int.fract_nonneg _)) (by positivity)

private lemma seriesTerm_zero (a : ℝ) : seriesTerm a 0 = 0 := by
  simp [seriesTerm, weight]

/-- The one-variable identity in the finite-sum source, now with convergent series. -/
private theorem hasSum_seriesTerm (a : ℝ) (ha : 1 < a) (hia : Irrational a) :
    HasSum (seriesTerm a) (Real.log a - R a + 1) := by
  have hM := count_tendsto a ha
  have hR0 := (summable_term a hia ha.le).hasSum.tendsto_sum_nat
  have hM1 : Tendsto (fun N : ℕ => count a N + 1) atTop atTop :=
    (Filter.tendsto_add_atTop_nat 1).comp hM
  have hR1 := hR0.comp hM1
  have hR : Tendsto (fun N : ℕ => ∑ m ∈ Icc 1 (count a N), term a m)
      atTop (𝓝 (R a)) := by
    convert hR1 using 1
    · ext N
      exact sum_one_range (term a) (term_zero a) (count a N)
    · rfl
  have hA : Tendsto (fun N : ℕ => a * (count a N : ℝ) / (N + 1 : ℕ))
      atTop (𝓝 (1 : ℝ)) := by
    convert (count_ratio_zero a ha).mul_const a using 1
    · ext N
      ring
    · have ha0 : a ≠ 0 := ne_of_gt (lt_trans zero_lt_one ha)
      field_simp
  have hfinite : Tendsto (fun N : ℕ => ∑ n ∈ Icc 1 N, seriesTerm a n)
      atTop (𝓝 (Real.log a - R a + 1)) := by
    convert ((harmonic_gap_tendsto a ha).sub hR).add hA using 1
    · ext N
      rw [finite_identity a ha hia N]
  apply (hasSum_iff_tendsto_nat_of_nonneg (seriesTerm_nonneg a ha) _).2
  apply (Filter.tendsto_add_atTop_iff_nat 1).1
  change Tendsto (fun N : ℕ => ∑ n ∈ range (N + 1), seriesTerm a n)
    atTop (𝓝 (Real.log a - R a + 1))
  convert hfinite using 1
  ext N
  exact (sum_one_range (seriesTerm a) (seriesTerm_zero a) N).symm

/-!
The finite identity is `H_N - H_M - R_M(a) + a M/(N+1)`, with
`M = ⌊(N+1)/a⌋`. The floor reciprocity lemma `count_place` is the exact
finite interchange from `work/330197.tex`. The two harmonic terms converge to
`log a` by Euler–Mascheroni asymptotics, while `M/(N+1) → 1/a` follows from
`tendsto_nat_floor_div_atTop`. Subtracting the one-variable equations gives
the signed two-variable identity required by `Identity`.
-/

/-- The signed Beatty logarithm identity, with no carried hypothesis. -/
theorem beatty_identity : Identity := by
  intro a b hia hib ha hb
  have hsa := hasSum_seriesTerm a ha hia
  have hsb := hasSum_seriesTerm b hb hib
  have hterm (n : ℕ) :
      (a * Int.fract ((n + 1) / a) - b * Int.fract ((n + 1) / b)) /
          ((n : ℝ) * (n + 1)) = seriesTerm a n - seriesTerm b n := by
    unfold seriesTerm weight
    ring
  have hsum : (∑' n : ℕ,
      (a * Int.fract ((n + 1) / a) - b * Int.fract ((n + 1) / b)) /
        ((n : ℝ) * (n + 1))) =
      (Real.log a - R a + 1) - (Real.log b - R b + 1) := by
    calc
      _ = ∑' n : ℕ, (seriesTerm a n - seriesTerm b n) := tsum_congr hterm
      _ = _ := (hsa.sub hsb).tsum_eq
  rw [E, hsum, Real.log_div (ne_of_gt (lt_trans zero_lt_one ha))
    (ne_of_gt (lt_trans zero_lt_one hb))]
  ring

/-- Polanco's Conjecture 1, now discharged from the proven identity. -/
theorem polanco_conjecture1 : Conjecture1 := conjecture1_of_identity beatty_identity

end Principia.MathDB.P330197

namespace Principia.MathDB.P330197.Sharp
open Filter Finset Topology

/-! ## Majorants at the two endpoints

Index zero contributes zero throughout. At index one, the first majorant is
zero and the second is one. Keeping this term separate is essential when
the slope is between one and two.
-/

noncomputable def tailOne (m : ℕ) : ℝ := 1 / ((m : ℝ) * (m - 1))
noncomputable def peak (m : ℕ) : ℝ := 1 / ((m : ℝ) * (2 * m - 1))

theorem tailOne_nonneg (m : ℕ) : 0 ≤ tailOne m := by
  rcases m with _ | m
  · norm_num [tailOne]
  · simp only [tailOne, Nat.cast_succ, add_sub_cancel_right]
    positivity

theorem peak_nonneg (m : ℕ) : 0 ≤ peak m := by
  rcases m with _ | m
  · norm_num [peak]
  · have h : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by simp
    exact div_nonneg zero_le_one (mul_nonneg (by positivity) (by linarith))

theorem partial_tailOne (n : ℕ) :
    ∑ m ∈ range (n + 2), tailOne m = 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num [sum_range_succ, tailOne]
  | succ n ih =>
    rw [show n + 1 + 2 = n + 2 + 1 by omega, sum_range_succ, ih, tailOne]
    push_cast
    rw [show (n : ℝ) + 2 - 1 = n + 1 by ring]
    field_simp
    ring

theorem hasSum_tailOne : HasSum tailOne 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg tailOne_nonneg, ← tendsto_add_atTop_iff_nat 2]
  simp_rw [partial_tailOne]
  simpa using (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem partial_peak (n : ℕ) :
    ∑ m ∈ range (n + 1), peak m =
      2 * ((harmonic (2 * n) : ℝ) - (harmonic n : ℝ)) := by
  induction n with
  | zero => norm_num [peak]
  | succ n ih =>
    rw [sum_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
        harmonic_succ (2 * n + 1), harmonic_succ (2 * n), harmonic_succ n, peak]
    push_cast
    rw [show 2 * ((n : ℝ) + 1) - 1 = 2 * n + 1 by ring]
    field_simp
    ring

theorem hasSum_peak : HasSum peak (2 * Real.log 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg peak_nonneg, ← tendsto_add_atTop_iff_nat 1]
  have twice : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => n) (by intro n; omega) tendsto_id
  have h := (Real.tendsto_harmonic_sub_log.comp twice).sub Real.tendsto_harmonic_sub_log
  have h' := (tendsto_const_nhds (x := (2 : ℝ))).mul
    (h.add (tendsto_const_nhds (x := Real.log 2)))
  rw [sub_self, zero_add] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  simp only [Function.comp_apply, partial_peak, Nat.cast_mul, Nat.cast_ofNat]
  rw [Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr hn)]
  ring

/-- Majorize a single term using only the distance from a real to its floor. -/
theorem term_majorant (a : ℝ) (ha : 1 < a) {m : ℕ} (hm : 0 < m) :
    term a m ≤ 1 / ((m : ℝ) * (a * m - 1)) := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpos : 0 < a * m - 1 := by nlinarith
  have hf : a * m - 1 ≤ (⌊a * m⌋ : ℝ) := by linarith [Int.lt_floor_add_one (a * m)]
  rw [term_eq a ha.le hm]
  exact div_le_div₀ zero_le_one (Int.fract_lt_one _).le (by positivity)
    (mul_le_mul_of_nonneg_left hf (by positivity))

theorem term_le_peak (a : ℝ) (ha : 2 ≤ a) (m : ℕ) : term a m ≤ peak m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · norm_num [peak]
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  refine (term_majorant a (by linarith) hm).trans ?_
  unfold peak
  refine one_div_le_one_div_of_le (mul_pos (by positivity) (by linarith)) ?_
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

/-- Secant inequality for the reciprocal of a positive affine function. -/
theorem chord (a m : ℝ) (ha : 1 < a) (ha' : a < 2) (hm : 1 < m) :
    1 / (m * (a * m - 1)) ≤
      (2 - a) * (1 / (m * (m - 1))) + (a - 1) * (1 / (m * (2 * m - 1))) := by
  have hp : 0 < a * m - 1 := by nlinarith
  have hq : 0 < 2 * m - 1 := by linarith
  have ht : 0 < m - 1 := by linarith
  have hdiff : (2 - a) * (1 / (m * (m - 1))) + (a - 1) * (1 / (m * (2 * m - 1))) -
      1 / (m * (a * m - 1)) =
      (2 - a) * (a - 1) * m / ((m - 1) * (2 * m - 1) * (a * m - 1)) := by
    field_simp
    ring
  rw [← sub_nonneg, hdiff]
  have : 0 < 2 - a := by linarith
  have : 0 < a - 1 := by linarith
  positivity

theorem term_le_chord (a : ℝ) (ha : 1 < a) (ha' : a < 2) (m : ℕ) :
    term a m ≤ (2 - a) * tailOne m + (a - 1) * peak m := by
  rcases lt_trichotomy m 1 with h | rfl | h
  · have : m = 0 := by omega
    norm_num [this, tailOne, peak]
  · have hf : ⌊a⌋ = 1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    simp [tailOne, peak, term, hf]
    linarith
  · exact (term_majorant a ha (by omega)).trans
      (chord a m ha ha' (by exact_mod_cast h))

theorem R_le_peak (a : ℝ) (hi : Irrational a) (ha : 1 < a) : R a ≤ 2 * Real.log 2 := by
  have hs : HasSum (term a) (R a) := (summable_term a hi ha.le).hasSum
  rcases lt_or_ge a 2 with h | h
  · have hsum := (hasSum_tailOne.mul_left (2 - a)).add (hasSum_peak.mul_left (a - 1))
    refine (hasSum_le (term_le_chord a ha h) hs hsum).trans ?_
    nlinarith [Real.log_two_gt_d9]
  · exact hasSum_le (term_le_peak a h) hs hasSum_peak

end Principia.MathDB.P330197.Sharp

namespace Principia.MathDB.P330197.Sharp
open Filter Finset Topology

/-! ## The two sides of the jump at two -/

theorem norm_term_le (a : ℝ) (ha : 1 ≤ a) (m : ℕ) : ‖term a m‖ ≤ 1 / (m : ℝ) ^ 2 := by
  have h : 0 ≤ term a m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [term_eq a ha hm]
      have hp : (0 : ℝ) < (⌊a * m⌋ : ℝ) := by exact_mod_cast floor_pos a ha hm
      exact div_nonneg (Int.fract_nonneg _) (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg h]
  exact term_le a ha m

theorem term_left (m : ℕ) :
    Tendsto (fun x => term x m) (𝓝[<] (2 : ℝ)) (𝓝 (peak m)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [peak]
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpos : 0 < 2 * (m : ℝ) - 1 := by linarith
  have hv : Tendsto (fun x : ℝ => x) (𝓝[<] (2 : ℝ)) (𝓝 2) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : peak m = 2 / (2 * (m : ℝ) - 1) - 1 / m := by
    unfold peak
    rw [div_sub_div _ _ hpos.ne' (by positivity : (m : ℝ) ≠ 0)]
    congr 1 <;> ring
  rw [hlim]
  refine ((hv.div_const (2 * (m : ℝ) - 1)).sub_const (1 / (m : ℝ))).congr' ?_
  have hlow := (hv.mul_const (m : ℝ)).eventually_const_lt
    (show 2 * (m : ℝ) - 1 < 2 * (m : ℝ) by linarith)
  filter_upwards [hlow, self_mem_nhdsWithin] with x hx hx'
  change x < 2 at hx'
  have hf : ⌊x * (m : ℝ)⌋ = 2 * (m : ℤ) - 1 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · exact hx.le
    · linarith [mul_lt_mul_of_pos_right hx' (show (0 : ℝ) < m by positivity)]
  rw [term, hf]
  push_cast
  rfl

theorem term_right (m : ℕ) :
    Tendsto (fun x => term x m) (𝓝[>] (2 : ℝ)) (𝓝 0) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hv : Tendsto (fun x : ℝ => x) (𝓝[>] (2 : ℝ)) (𝓝 2) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : (2 : ℝ) / (2 * (m : ℝ)) - 1 / m = 0 := by field_simp; ring
  rw [← hlim]
  refine ((hv.div_const (2 * (m : ℝ))).sub_const (1 / (m : ℝ))).congr' ?_
  have hhigh := (hv.mul_const (m : ℝ)).eventually_lt_const
    (show 2 * (m : ℝ) < 2 * (m : ℝ) + 1 by linarith)
  filter_upwards [hhigh, self_mem_nhdsWithin] with x hx hx'
  change 2 < x at hx'
  have hf : ⌊x * (m : ℝ)⌋ = 2 * (m : ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    exact ⟨mul_le_mul_of_nonneg_right hx'.le (by positivity), hx⟩
  rw [term, hf]
  push_cast
  rfl

theorem R_left : Tendsto R (𝓝[<] (2 : ℝ)) (𝓝 (2 * Real.log 2)) := by
  rw [← hasSum_peak.tsum_eq]
  refine tendsto_tsum_of_dominated_convergence (f := term) summable_basel term_left ?_
  filter_upwards [Ioo_mem_nhdsLT (show (1 : ℝ) < 2 by norm_num)] with a ha
  exact norm_term_le a ha.1.le

theorem R_right : Tendsto R (𝓝[>] (2 : ℝ)) (𝓝 0) := by
  have h : Tendsto R (𝓝[>] (2 : ℝ)) (𝓝 (∑' _m : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (f := term) summable_basel term_right ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    change 2 < a at ha
    exact norm_term_le a (by linarith)
  simpa using h

/-- Complementary slopes come from the involution x ↦ x / (x - 1). -/
theorem mate_tendsto :
    Tendsto (fun x : ℝ => x / (x - 1)) (𝓝[<] 2) (𝓝[>] 2) := by
  have hv : Tendsto (fun x : ℝ => x) (𝓝[<] (2 : ℝ)) (𝓝 2) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · convert hv.div (hv.sub_const 1) (by norm_num : (2 : ℝ) - 1 ≠ 0) using 2 <;> norm_num
  · filter_upwards [Ioo_mem_nhdsLT (show (1 : ℝ) < 2 by norm_num)] with x hx
    exact (lt_div_iff₀ (sub_pos.mpr hx.1)).mpr (by linarith [hx.2])

theorem mate_irrational (a : ℝ) (ha : 1 < a) (hi : Irrational a) :
    Irrational (a / (a - 1)) := by
  have h1 : a - 1 ≠ 0 := (sub_pos.mpr ha).ne'
  have h2 : a / (a - 1) = (a - 1)⁻¹ + 1 := by field_simp; ring
  rw [h2]
  simpa using ((hi.sub_natCast 1).inv.add_natCast 1)

/-- Along the complementary curve the signed difference tends to the bound. -/
theorem R_complement_limit :
    Tendsto (fun x : ℝ => R x - R (x / (x - 1))) (𝓝[<] 2) (𝓝 (2 * Real.log 2)) := by
  simpa [Function.comp_def] using R_left.sub (R_right.comp mate_tendsto)

/-- Every smaller bound fails even for complementary irrational slopes. -/
theorem approach (c : ℝ) (hc : c < 2 * Real.log 2) :
    ∃ a b : ℝ, Irrational a ∧ Irrational b ∧ 1 < a ∧ 1 < b ∧
      1 / a + 1 / b = 1 ∧ c < R a - R b := by
  have hall : ∀ᶠ a : ℝ in 𝓝[<] 2,
      a ∈ Set.Ioo (1 : ℝ) 2 ∧ c < R a - R (a / (a - 1)) :=
    Filter.Eventually.and (Ioo_mem_nhdsLT (by norm_num)) (R_complement_limit.eventually_const_lt hc)
  obtain ⟨l, hl, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hall
  obtain ⟨a, hi, hl', ha'⟩ := exists_irrational_btwn (show l < 2 from hl)
  obtain ⟨⟨ha, _⟩, hd⟩ := hs (show a ∈ Set.Ioo l 2 from ⟨hl', ha'⟩)
  have hp := sub_pos.mpr ha
  refine ⟨a, a / (a - 1), hi, mate_irrational a ha hi, ha, ?_, ?_, hd⟩
  · exact (lt_div_iff₀ hp).mpr (by linarith)
  · have : 0 < a := by linarith
    field_simp
    ring

end Principia.MathDB.P330197.Sharp

namespace Principia.MathDB.P330197
open Finset

/-! ## A strict finite remainder and an explicit complementary example -/

/-- Truncating after L positive terms leaves a strictly positive error below 1/L. -/
theorem beatty_remainder (a : ℝ) (ia : Irrational a) (ha : 1 < a) (L : ℕ) (hL : 0 < L) :
    0 < R a - ∑ m ∈ range (L + 1), term a m ∧
    R a - ∑ m ∈ range (L + 1), term a m < 1 / (L : ℝ) := by
  obtain _ | n := L
  · omega
  let k := n + 2
  have ht := summable_term a ia ha.le
  have hs := Sharp.hasSum_tailOne.summable
  have ht' := (summable_nat_add_iff k).mpr ht
  have hs' := (summable_nat_add_iff k).mpr hs
  have hm (i : ℕ) : term a (i + k) < Sharp.tailOne (i + k) := by
    have h : 1 < i + k := by dsimp [k]; omega
    have h' : (1 : ℝ) < (i + k : ℕ) := by exact_mod_cast h
    refine lt_of_le_of_lt (term_le a ha.le _) ?_
    unfold Sharp.tailOne
    apply one_div_lt_one_div_of_lt (mul_pos (by linarith) (by linarith))
    nlinarith
  have hp := ht'.tsum_pos (fun i => term_nonneg a ia ha.le (i + k)) 0
    (term_pos a ia ha.le (by dsimp [k]; omega))
  have hq := ht'.tsum_lt_tsum (fun i => (hm i).le) (hm 0) hs'
  have hb := hs.sum_add_tsum_nat_add k
  rw [Sharp.hasSum_tailOne.tsum_eq, Sharp.partial_tailOne n] at hb
  have hd := ht.sum_add_tsum_nat_add k
  change 0 < R a - ∑ m ∈ range k, term a m ∧
    R a - ∑ m ∈ range k, term a m < 1 / ((n + 1 : ℕ) : ℝ)
  rw [R, ← hd, add_sub_cancel_left, Nat.cast_succ]
  exact ⟨hp, by linarith⟩

private lemma first_five (a b : ℝ) (ha : 99 / 50 < a) (ha' : a < 2)
    (hb : 2 < b) (hb' : b < 99 / 49) :
    50579 / 49000 < (∑ m ∈ range 6, term a m) - (∑ m ∈ range 6, term b m) - 1 / 5 := by
  have hf (x : ℝ) (m : ℕ) (l : ℤ) (h : (l : ℝ) ≤ x * m) (h' : x * m < (l : ℝ) + 1) :
      term x m = x / (l : ℝ) - 1 / m := by
    rw [term, Int.floor_eq_iff.mpr ⟨h, h'⟩]
  have fa (m : ℕ) (h : 1 ≤ m) (h' : m ≤ 5) :
      term a m = a / ((2 * (m : ℤ) - 1 : ℤ) : ℝ) - 1 / m := by
    have u : (1 : ℝ) ≤ m := by exact_mod_cast h
    have v : (m : ℝ) ≤ 5 := by exact_mod_cast h'
    apply hf <;> push_cast <;> nlinarith
  have fb (m : ℕ) (h : 1 ≤ m) (h' : m ≤ 5) :
      term b m = b / ((2 * (m : ℤ) : ℤ) : ℝ) - 1 / m := by
    have u : (1 : ℝ) ≤ m := by exact_mod_cast h
    have v : (m : ℝ) ≤ 5 := by exact_mod_cast h'
    apply hf <;> push_cast <;> nlinarith
  simp only [sum_range_succ, sum_range_zero, term_zero]
  simp only [fa 1 (by decide) (by decide), fa 2 (by decide) (by decide),
    fa 3 (by decide) (by decide), fa 4 (by decide) (by decide), fa 5 (by decide) (by decide),
    fb 1 (by decide) (by decide), fb 2 (by decide) (by decide), fb 3 (by decide) (by decide),
    fb 4 (by decide) (by decide), fb 5 (by decide) (by decide)]
  norm_num
  linarith

theorem explicit_lower_R (a b : ℝ) (ia : Irrational a) (ib : Irrational b)
    (ha : 99 / 50 < a) (ha' : a < 2) (hb : 2 < b) (hb' : b < 99 / 49) :
    50579 / 49000 < R a - R b := by
  have h := (beatty_remainder a ia (by linarith) 5 (by decide)).1
  have k := (beatty_remainder b ib (by linarith) 5 (by decide)).2
  norm_num only [Nat.cast_ofNat] at k
  linarith [first_five a b ha ha' hb hb']

theorem explicit_pair :
    let a := 2 - Real.sqrt 2 / 100
    let b := a / (a - 1)
    Irrational a ∧ Irrational b ∧ 1 < a ∧ 1 < b ∧ 1 / a + 1 / b = 1 ∧
      50579 / 49000 < R a - R b := by
  intro a b
  have hs : Real.sqrt 2 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hs' : 0 < Real.sqrt 2 := by positivity
  have ia : Irrational a := by
    simpa [a] using
      (irrational_sqrt_two.div_natCast (show (100 : ℕ) ≠ 0 by decide)).natCast_sub 2
  have ha : 99 / 50 < a := by unfold a; linarith
  have ha' : a < 2 := by unfold a; linarith
  have hp : 0 < a - 1 := by linarith
  have ib : Irrational b := Sharp.mate_irrational a (by linarith) ia
  have hb : 2 < b := (lt_div_iff₀ hp).mpr (by linarith)
  have hb' : b < 99 / 49 := (div_lt_iff₀ hp).mpr (by linarith)
  refine ⟨ia, ib, by linarith, by linarith, ?_, explicit_lower_R a b ia ib ha ha' hb hb'⟩
  have : 0 < a := by linarith
  unfold b
  field_simp
  ring

end Principia.MathDB.P330197

namespace Principia.MathDB.P330197

/-! ## Sharpness for Polanco's original expression -/

/-- Absolute errors for all admissible irrational pairs. -/
def allErrors : Set ℝ := {v | ∃ a b : ℝ, Irrational a ∧ Irrational b ∧
  1 < a ∧ 1 < b ∧ v = |E a b|}

/-- Absolute errors of complementary Beatty pairs. -/
def complementaryErrors : Set ℝ := {v | ∃ a b : ℝ, Irrational a ∧ Irrational b ∧
  1 < a ∧ 1 < b ∧ 1 / a + 1 / b = 1 ∧ v = |E a b|}

theorem complementary_subset : complementaryErrors ⊆ allErrors := by
  rintro _ ⟨a, b, ha, hb, h1, h2, _, rfl⟩
  exact ⟨a, b, ha, hb, h1, h2, rfl⟩

/-- The bound is strict at every admissible pair. -/
theorem beatty_strict_bound (a b : ℝ) (ia : Irrational a) (ib : Irrational b)
    (ha : 1 < a) (hb : 1 < b) : |E a b| < 2 * Real.log 2 := by
  rw [beatty_identity a b ia ib ha hb]
  exact abs_sub_lt_of_pos_of_le (R_pos a ia ha.le) (Sharp.R_le_peak a ia ha)
    (R_pos b ib hb.le) (Sharp.R_le_peak b ib hb)

/-- A complementary pair defeats each smaller constant, even for the signed error. -/
theorem beatty_approach (c : ℝ) (hc : c < 2 * Real.log 2) :
    ∃ a b : ℝ, Irrational a ∧ Irrational b ∧ 1 < a ∧ 1 < b ∧
      1 / a + 1 / b = 1 ∧ c < E a b := by
  obtain ⟨a, b, ia, ib, ha, hb, hpair, hd⟩ := Sharp.approach c hc
  exact ⟨a, b, ia, ib, ha, hb, hpair, by rwa [beatty_identity a b ia ib ha hb]⟩

theorem beatty_counterexample :
    ∃ a b : ℝ, Irrational a ∧ Irrational b ∧ 1 < a ∧ 1 < b ∧
      1 / a + 1 / b = 1 ∧ 1 < |E a b| := by
  obtain ⟨a, b, ia, ib, ha, hb, hp, h⟩ := beatty_approach 1 (by linarith [Real.log_two_gt_d9])
  exact ⟨a, b, ia, ib, ha, hb, hp, h.trans_le (le_abs_self _)⟩

/-- The same supremum and nonattainment hold for every family between the two. -/
theorem beatty_supremum {s : Set ℝ} (hs : complementaryErrors ⊆ s) (hs' : s ⊆ allErrors) :
    s.Nonempty ∧ sSup s = 2 * Real.log 2 ∧ 2 * Real.log 2 ∉ s := by
  have below : ∀ v ∈ s, v < 2 * Real.log 2 := by
    intro v hv
    obtain ⟨a, b, ia, ib, ha, hb, rfl⟩ := hs' hv
    exact beatty_strict_bound a b ia ib ha hb
  have above : ∀ c < 2 * Real.log 2, ∃ v ∈ s, c < v := by
    intro c hc
    obtain ⟨a, b, ia, ib, ha, hb, hp, hd⟩ := beatty_approach c hc
    exact ⟨|E a b|, hs ⟨a, b, ia, ib, ha, hb, hp, rfl⟩, hd.trans_le (le_abs_self _)⟩
  obtain ⟨v, hv, _⟩ := above 1 (by linarith [Real.log_two_gt_d9])
  have ne : s.Nonempty := ⟨v, hv⟩
  exact ⟨ne, csSup_eq_of_forall_le_of_forall_lt_exists_gt ne
    (fun w hw => (below w hw).le) above, fun hx => (below _ hx).false⟩

/-- Both suprema are 2 log 2. Neither is a maximum. -/
theorem beatty_optimal :
    sSup allErrors = 2 * Real.log 2 ∧ 2 * Real.log 2 ∉ allErrors ∧
    sSup complementaryErrors = 2 * Real.log 2 ∧ 2 * Real.log 2 ∉ complementaryErrors := by
  have h := beatty_supremum complementary_subset (Set.Subset.rfl)
  have hc := beatty_supremum (Set.Subset.rfl) complementary_subset
  exact ⟨h.2.1, h.2.2, hc.2⟩


/-- The five-term certificate for the explicit pair, in terms of the original error. -/
theorem beatty_explicit_counterexample :
    let a := 2 - Real.sqrt 2 / 100
    let b := a / (a - 1)
    Irrational a ∧ Irrational b ∧ 1 < a ∧ 1 < b ∧ 1 / a + 1 / b = 1 ∧
      50579 / 49000 < E a b := by
  intro a b
  obtain ⟨ia, ib, ha, hb, hp, h⟩ := explicit_pair
  exact ⟨ia, ib, ha, hb, hp, by rwa [beatty_identity a b ia ib ha hb]⟩

/-- Polanco's second proposed bound fails even in the complementary family. -/
theorem polanco_conjecture2_false :
    ¬ ∀ a b : ℝ, Irrational a → Irrational b → 1 < a → 1 < b →
      1 / a + 1 / b = 1 → |E a b| < 1 := by
  intro h
  obtain ⟨a, b, ia, ib, ha, hb, hp, hd⟩ := beatty_counterexample
  exact (h a b ia ib ha hb hp).not_ge hd.le

end Principia.MathDB.P330197
