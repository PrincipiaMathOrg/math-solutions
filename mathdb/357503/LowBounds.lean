import SixSource
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

namespace WakhareSix

private def alphaFun (x : ℝ) : ℝ := x ^ 30 * (1 + x)

private theorem alphaFun_continuous : Continuous alphaFun := by
  unfold alphaFun
  fun_prop

private theorem alphaFun_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    alphaFun x ≤ alphaFun y := by
  unfold alphaFun
  have hp : x ^ 30 ≤ y ^ 30 := by gcongr
  have h1 : 0 ≤ 1 + x := by linarith
  have hy : 0 ≤ y ^ 30 := pow_nonneg (le_trans hx hxy) _
  calc
    x ^ 30 * (1 + x) ≤ y ^ 30 * (1 + x) := mul_le_mul_of_nonneg_right hp h1
    _ ≤ y ^ 30 * (1 + y) := mul_le_mul_of_nonneg_left (by linarith) hy

private theorem alphaFun_strict {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    alphaFun x < alphaFun y := by
  unfold alphaFun
  have hp : x ^ 30 < y ^ 30 := by gcongr
  have h1 : 0 < 1 + x := by linarith
  have hy : 0 ≤ y ^ 30 := pow_nonneg (le_trans hx (le_of_lt hxy)) _
  calc
    x ^ 30 * (1 + x) < y ^ 30 * (1 + x) := mul_lt_mul_of_pos_right hp h1
    _ ≤ y ^ 30 * (1 + y) := mul_le_mul_of_nonneg_left (by linarith) hy

private theorem alphaFun_lower : alphaFun ((97752 : ℝ) / 100000) < 1 := by
  norm_num [alphaFun]

private theorem alphaFun_upper : 1 < alphaFun ((97753 : ℝ) / 100000) := by
  norm_num [alphaFun]

theorem alpha_bounds_aux (a : ℝ) (ha : 0 < a) (heq : a ^ 30 * (1 + a) = 1) :
    97752 < 100000 * a ∧ 100000 * a < 97753 := by
  have hlow : (97752 : ℝ) / 100000 < a := by
    by_contra h
    have hle : a ≤ (97752 : ℝ) / 100000 := le_of_not_gt h
    have hf := alphaFun_mono (le_of_lt ha) hle
    have heq' : alphaFun a = 1 := heq
    linarith [alphaFun_lower]
  have hupp : a < (97753 : ℝ) / 100000 := by
    by_contra h
    have hle : (97753 : ℝ) / 100000 ≤ a := le_of_not_gt h
    have hf := alphaFun_mono (by norm_num) hle
    have heq' : alphaFun a = 1 := heq
    linarith [alphaFun_upper]
  constructor <;> linarith

theorem exists_unique_alpha : ∃! a : ℝ, 0 < a ∧ a ^ 30 * (1 + a) = 1 := by
  have hmem : (1 : ℝ) ∈ Set.Icc (alphaFun 0) (alphaFun 1) := by
    norm_num [alphaFun]
  obtain ⟨a, haI, heq⟩ :=
    (intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
      alphaFun_continuous.continuousOn) hmem
  have ha : 0 < a := by
    rcases lt_or_eq_of_le haI.1 with hpos | hzero
    · exact hpos
    · have hz : a = 0 := hzero.symm
      simp [hz, alphaFun] at heq
  refine ⟨a, ⟨ha, heq⟩, ?_⟩
  intro b hb
  have hbfun : alphaFun b = 1 := hb.2
  rcases lt_trichotomy a b with hab | hab | hab
  · have h := alphaFun_strict (le_of_lt ha) hab
    rw [heq, hbfun] at h
    exact False.elim ((lt_irrefl (1 : ℝ)) h)
  · exact hab.symm
  · have h := alphaFun_strict (le_of_lt hb.1) hab
    rw [heq, hbfun] at h
    exact False.elim ((lt_irrefl (1 : ℝ)) h)

end WakhareSix
