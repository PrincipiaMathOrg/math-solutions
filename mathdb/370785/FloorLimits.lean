import ResidueMean

/-!
# Slopes of two square-root sums

Only the elementary finite reductions and the mean-square argument are
used here. All limits are taken through natural numbers. No prime-number
or class-number theorem is needed.
-/
namespace Principia.MathDB.Problem357173
open Filter Topology
noncomputable section

theorem divisibility_root_limit :
    Tendsto (fun n : ℕ => (Nat.floorRoot 2 n : ℝ) / n) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε^2)
  refine ⟨N, fun n hn => ?_⟩
  have h : 1/ε^2 < n := hN.trans_le (by exact_mod_cast hn)
  have hp : (0:ℝ) < n := lt_trans (by positivity) h
  have hn' : 0 < n := by exact_mod_cast hp
  have hr : (Nat.floorRoot 2 n : ℝ)^2 ≤ n := by
    exact_mod_cast Nat.le_of_dvd hn' Nat.floorRoot_pow_dvd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hp]
  rw [div_lt_iff₀ (by positivity)] at h
  by_contra! hbad
  linarith [pow_le_pow_left₀ (show 0 ≤ ε*n by positivity) hbad 2,
    mul_lt_mul_of_pos_right h hp]

/-- The finite remainder, defined solely using natural residues. -/
def residueLoss (p : ℕ) : ℝ :=
  ((p : ℝ) - Nat.floorRoot 2 p)/4 - (squareResidues p : ℝ)/(2*p)

theorem residueLoss_identity (p : ℕ) (hp : 0 < p) :
    (squareResidues p : ℝ) =
      p*((p:ℝ)-Nat.floorRoot 2 p)/2 - 2*p*residueLoss p := by
  unfold residueLoss
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  field_simp
  ring

theorem residueLoss_limit :
    Tendsto (fun n : ℕ => residueLoss n / n) atTop (𝓝 0) := by
  have h := (((tendsto_const_nhds (x := (1:ℝ))).sub
      divisibility_root_limit).div_const 4).sub (squareResidues_limit.div_const 2)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  unfold residueLoss
  field_simp

theorem four_step_atTop (s : ℕ) : Tendsto (fun n : ℕ => 4*n+s) atTop atTop := by
  refine tendsto_atTop.2 (fun m => ?_)
  filter_upwards [eventually_ge_atTop m] with n hn
  omega

/-- The centered sum f of Chamberland and Dilcher. -/
def quarterDefect (p : ℕ) : ℝ :=
  (firstFloors p (p/4) : ℝ) - ((p : ℝ)^2-1)/12

private def corner (s : ℕ) : ℝ :=
  -(1-(s:ℝ))/8 - 1/4 - (if s%2 = 0 then 1/8 else 0)
    + (if s = 0 then 1/2 else 0)

private theorem reduced_quarter (p s : ℕ) (hp : 0 < p) (hs : p%4 = s) :
    (1-(s:ℝ))/8 + (Nat.floorRoot 2 p : ℝ)/p/4 -
      residueLoss p/p + corner s * (1/(p:ℝ)) = quarterDefect p/p := by
  have h := quarter_reduction p (residueLoss p) hp (residueLoss_identity p hp)
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have h2 : p%2 = s%2 := by omega
  unfold quarterDefect corner
  rw [h, h2, hs]
  field_simp
  ring

/-- All four progression limits, with the numerator and denominator on
the same progression. -/
theorem quarter_progression (s : ℕ) (hs : s < 4) :
    Tendsto (fun n : ℕ => quarterDefect (4*n+s) / ((4*n+s : ℕ) : ℝ))
      atTop (𝓝 ((1-(s:ℝ))/8)) := by
  have hf := four_step_atTop s
  have h := (((tendsto_const_nhds (x := (1-(s:ℝ))/8)).add
    ((divisibility_root_limit.comp hf).div_const 4)).sub
    (residueLoss_limit.comp hf)).add
    ((tendsto_const_nhds (x := corner s)).mul
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hf))
  rw [zero_div, add_zero, sub_zero, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact reduced_quarter (4*n+s) s (by omega) (by omega)

/-- Conjecture 7.5, with the index in (7.14) corrected. -/
theorem corrected75 :
    Tendsto (fun n : ℕ => quarterDefect (4*n) / ((4*n : ℕ) : ℝ)) atTop (𝓝 (1/8)) ∧
    Tendsto (fun n : ℕ => quarterDefect (4*n+1) / ((4*n+1 : ℕ) : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => quarterDefect (4*n+2) / ((4*n+2 : ℕ) : ℝ)) atTop (𝓝 (-1/8)) ∧
    Tendsto (fun n : ℕ => quarterDefect (4*n+3) / ((4*n+3 : ℕ) : ℝ)) atTop (𝓝 (-1/4)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Nat.add_zero, Nat.cast_zero, sub_zero] using
      (quarter_progression 0 (by decide))
  · convert quarter_progression 1 (by decide) using 1; norm_num
  · convert quarter_progression 2 (by decide) using 1; norm_num
  · convert quarter_progression 3 (by decide) using 1; norm_num

/-- The literal numerator f(4n+2) in (7.14) instead gives −1/8. -/
theorem printed75_limit :
    Tendsto (fun n : ℕ => quarterDefect (4*n+2) / ((4*n+3 : ℕ) : ℝ))
      atTop (𝓝 (-1/8)) := by
  have h := corrected75.2.2.1.mul ((tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (four_step_atTop 3)))
  rw [sub_zero, mul_one] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

theorem printed75_false :
    ¬ Tendsto (fun n : ℕ => quarterDefect (4*n+2) / ((4*n+3 : ℕ) : ℝ))
      atTop (𝓝 (-1/4)) := by
  intro h
  have e := tendsto_nhds_unique printed75_limit h
  norm_num at e

/-- D/3 minus A in Garcia's Conjecture 6.6. Both floors use natural
square roots and the natural quotient M = n²/(4n−1). -/
def pairedGap (n : ℕ) : ℝ :=
  let q := 4*n-1
  let M := n^2/q
  ((M : ℝ)*q+2*n)/3 - (firstFloors q M + (secondFloors q M : ℝ))

private def boundedPart (n : ℕ) : ℝ :=
  (1+(epsilon (4*n-1) : ℝ))/2 - ((n%4 : ℕ) : ℝ)/6

private theorem small_part_limit :
    Tendsto (fun n : ℕ => boundedPart n / (n:ℝ)) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  refine ⟨N, fun n hn => ?_⟩
  have h : 1/ε < n := hN.trans_le (by exact_mod_cast hn)
  have hp : (0:ℝ) < n := lt_trans (by positivity) h
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  rw [div_lt_iff₀ hε] at h
  have h1 : ((n%4 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show n%4 ≤ 3 by omega)
  have h2 : (epsilon (4*n-1) : ℝ) ≤ 1 := by
    exact_mod_cast (show epsilon (4*n-1) ≤ 1 by unfold epsilon; split <;> omega)
  have h3 : (0:ℝ) ≤ ((n%4 : ℕ) : ℝ) := by positivity
  have h4 : (0:ℝ) ≤ (epsilon (4*n-1) : ℝ) := by positivity
  unfold boundedPart
  rw [abs_lt]
  constructor <;> linarith

private theorem gap_rewrite (n : ℕ) (hn : 4 ≤ n) :
    boundedPart n / n + residueLoss (4*n-1) / ((4*n-1 : ℕ) : ℝ) * (4 - 1/(n:ℝ)) =
      pairedGap n / n - ((n%4 : ℕ) : ℝ)/6 := by
  have hp : 0 < 4*n-1 := by omega
  have h := paired_reduction n (4*n-1) (n^2/(4*n-1)) (residueLoss (4*n-1)) hn
    (by omega) rfl (residueLoss_identity _ hp)
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp' : (0:ℝ) < ((4*n-1 : ℕ) : ℝ) := by exact_mod_cast hp
  have e : 4 - 1/(n:ℝ) = ((4*n-1 : ℕ) : ℝ) / n := by
    rw [Nat.cast_sub (show 1 ≤ 4*n by omega), Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    field_simp
  change pairedGap n = _ at h
  rw [e, div_mul_div_cancel₀ hp'.ne', h]
  unfold boundedPart
  field_simp
  ring

/-- A single limit giving all four slopes of Garcia's signed error. -/
theorem pairedGap_limit :
    Tendsto (fun n : ℕ => pairedGap n / n - ((n%4 : ℕ) : ℝ)/6) atTop (𝓝 0) := by
  have hf : Tendsto (fun n : ℕ => 4*n-1) atTop atTop := by
    refine tendsto_atTop.2 (fun m => ?_)
    filter_upwards [eventually_ge_atTop (m+1)] with n hn
    omega
  have h := small_part_limit.add ((residueLoss_limit.comp hf).mul
    ((tendsto_const_nhds (x := (4:ℝ))).sub
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))))
  rw [zero_mul,zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  exact gap_rewrite n hn

/-- Restriction to a progression. For the convention A−D/3 the sign
of the stated limit is reversed. -/
theorem pairedGap_progression (r : ℕ) (hr : r < 4) :
    Tendsto (fun n : ℕ => pairedGap (4*n+r) / ((4*n+r : ℕ) : ℝ))
      atTop (𝓝 ((r:ℝ)/6)) := by
  have h := (pairedGap_limit.comp (four_step_atTop r)).add
    (tendsto_const_nhds (x := (r:ℝ)/6))
  rw [zero_add] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, show (4*n+r)%4 = r by omega, sub_add_cancel]

/-- Uniform upper bound in the first r+1 rows. -/
theorem above_row (r : ℕ) (c : ℝ) (hc : (r:ℝ)/6 < c) :
    ∀ᶠ n : ℕ in atTop, n%4 ≤ r → |pairedGap n| ≤ c*n := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp pairedGap_limit _ (sub_pos.mpr hc)
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn hn' hr
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_lt] at h1
  have h2 : (0 : ℝ) < n := by exact_mod_cast hn'
  rw [← div_le_iff₀ h2]
  have ha : |pairedGap n| / n = |pairedGap n / n| := by rw [abs_div, abs_of_pos h2]
  rw [ha, abs_le]
  have hr' : ((n%4 : ℕ) : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) ≤ ((n%4 : ℕ) : ℝ) := by positivity
  constructor <;> linarith

theorem above_half (c : ℝ) (hc : 1/2 < c) :
    ∀ᶠ n : ℕ in atTop, |pairedGap n| ≤ c*n := by
  filter_upwards [above_row 3 c (by norm_num; linarith)] with n hn
  exact hn (by omega)

def pairedNumerator (n : ℕ) : ℕ :=
  let q := 4*n-1
  let M := n^2/q
  firstFloors q M + secondFloors q M

def pairedDenominator (n : ℕ) : ℕ :=
  (n^2/(4*n-1))*(4*n-1)+2*n

theorem pairedGap_eq (n : ℕ) :
    pairedGap n = (pairedDenominator n : ℝ)/3 - pairedNumerator n := by
  simp only [pairedGap, pairedDenominator, pairedNumerator,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

theorem pairedDenominator_lower (n : ℕ) (hn : 4 ≤ n) :
    (n:ℝ)^2 ≤ 2*(pairedDenominator n : ℝ) := by
  have h := Nat.mod_add_div (n^2) (4*n-1)
  have h' := Nat.mod_lt (n^2) (show 0 < 4*n-1 by omega)
  have h0 : 4*n ≤ n^2 := by nlinarith
  have hd : n^2 ≤ 2*pairedDenominator n := by
    unfold pairedDenominator
    rw [Nat.mul_comm (n^2/(4*n-1))]
    omega
  exact_mod_cast hd

/-- Garcia's original limit, with no restriction on 4n−1. -/
theorem garcia_limit :
    Tendsto (fun n : ℕ => (pairedNumerator n : ℝ) / pairedDenominator n)
      atTop (𝓝 (1/3)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (above_half 1 (by norm_num))
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨M,hM⟩ := exists_nat_gt (2/ε)
  refine ⟨N+M+4, fun n hn => ?_⟩
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl := pairedDenominator_lower n (by omega)
  have hd : 0 < (pairedDenominator n : ℝ) := by nlinarith
  have ha := hN n (by omega)
  rw [pairedGap_eq, one_mul] at ha
  have he : 2/ε < n := hM.trans_le (by exact_mod_cast (show M ≤ n by omega))
  rw [div_lt_iff₀ hε] at he
  have hne : (n:ℝ) < ε * pairedDenominator n := by
    linarith [mul_lt_mul_of_pos_right he hp, mul_le_mul_of_nonneg_left hl hε.le]
  rw [Real.dist_eq, abs_lt]
  rw [abs_le] at ha
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hd]
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hd]
    linarith

/-- Absorb the finite initial segment into a single nonnegative constant. -/
theorem uniform_above_row (r : ℕ) (c : ℝ) (hc : (r:ℝ)/6 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n%4 ≤ r → |pairedGap n| ≤ c*n+C := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (above_row r c hc)
  let C := ∑ i ∈ Finset.range N, |pairedGap i|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C, hC, fun n hn => ?_⟩
  rcases le_or_gt N n with h | h
  · exact (hN n h hn).trans (le_add_of_nonneg_right hC)
  · have hc0 : 0 < c := lt_of_le_of_lt (by positivity) hc
    have hb : |pairedGap n| ≤ C :=
      Finset.single_le_sum (f := fun i => |pairedGap i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr h)
    exact hb.trans (le_add_of_nonneg_left (by positivity))

theorem uniform_above_half (c : ℝ) (hc : 1/2 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |pairedGap n| ≤ c*n+C := by
  obtain ⟨C,hC,h⟩ := uniform_above_row 3 c (by norm_num; linarith)
  exact ⟨C,hC,fun n => h n (by omega)⟩

end
end Principia.MathDB.Problem357173
