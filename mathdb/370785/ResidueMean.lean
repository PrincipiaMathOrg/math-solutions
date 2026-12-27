import Problem357173Reduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The mean of all square residues

A finite differencing proof, without prime, class-number or Fourier hypotheses.
We bound the second moment of a translated sawtooth. One-sided control of
its increments recovers the value at zero, including all exact endpoints.
-/

namespace Principia.MathDB.Problem357173
open Finset Filter Topology

noncomputable section

private def tooth (n x : ℕ) : ℝ :=
  ((x%n : ℕ) : ℝ) - ((n : ℝ)-1)/2

private theorem tooth_period (n x : ℕ) : tooth n (x+n) = tooth n x := by
  simp [tooth]

private theorem shift_sum (n : ℕ) (f : ℕ → ℝ)
    (hf : ∀ k, f (k+n) = f k) (a : ℕ) :
    (∑ k ∈ range n, f (k+a)) = ∑ k ∈ range n, f k := by
  have h := sum_range_add f n a
  rw [Nat.add_comm n a, sum_range_add] at h
  simp only [Nat.add_comm a _, Nat.add_comm n _, hf] at h
  linarith

private theorem tooth_step (n x y : ℕ) :
    tooth n (x+y) ≤ tooth n x + y := by
  have h : (x+y)%n ≤ x%n + y := by
    rw [← Nat.mod_add_mod]
    exact Nat.mod_le _ _
  unfold tooth
  have hh : (((x+y)%n : ℕ) : ℝ) ≤ ↑(x%n) + (y : ℝ) := by exact_mod_cast h
  linarith

private theorem tooth_abs (n x : ℕ) (hn : 0 < n) : |tooth n x| ≤ n := by
  have h : ((x%n : ℕ) : ℝ) < n := by exact_mod_cast Nat.mod_lt x hn
  have h0 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ha : (0:ℝ) ≤ ↑(x%n) := by positivity
  unfold tooth
  rw [abs_le]
  constructor <;> linarith

private theorem tooth_zero (n : ℕ) (hn : 0 < n) :
    (∑ k ∈ range n, tooth n k) = 0 := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (sum_range_id_mul_two n)
  simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, Nat.cast_sub hn, Nat.cast_one] at h
  have he : (∑ k ∈ range n, tooth n k) =
      ∑ k ∈ range n, ((k : ℝ) - ((n : ℝ)-1)/2) := by
    exact sum_congr rfl (fun k hk => by simp [tooth,Nat.mod_eq_of_lt (mem_range.mp hk)])
  rw [he, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  linarith

private theorem tooth_mul_period (n x m : ℕ) : tooth n (x+n*m) = tooth n x := by
  simp [tooth]

private theorem zero_blocks (n x d : ℕ) (hn : 0 < n) :
    (∑ k ∈ range n, ∑ i ∈ range d, tooth n (x+d*k+i)) = 0 := by
  have block (m : ℕ) : (∑ k ∈ range m, ∑ i ∈ range d, tooth n (x+d*k+i)) =
      ∑ j ∈ range (d*m), tooth n (j+x) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]
      congr 1
      exact sum_congr rfl (fun i _ => by ring_nf)
  rw [block n]
  have z (m : ℕ) : (∑ j ∈ range (m*n), tooth n (j+x)) = 0 := by
    rw [shift_sum (m*n) (tooth n) (fun k => by rw [Nat.mul_comm m n, tooth_mul_period])]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, sum_range_add, ih, zero_add]
      rw [← tooth_zero n hn]
      exact sum_congr rfl (fun j _ => by rw [Nat.add_comm, Nat.mul_comm m n, tooth_mul_period])
  exact z d

/-- A progression with step d visits n terms. Fill each gap with d
consecutive terms. The resulting d full periods have zero total. -/
private theorem linear_tooth (n x d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    |∑ k ∈ range n, tooth n (x+d*k)| ≤ (n : ℝ)*d := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have H : (∑ k ∈ range n, tooth n (x+d*k+d)) =
      ∑ k ∈ range n, tooth n (x+d*k) := by
    have h := shift_sum n (fun k => tooth n (x+d*k)) (fun k => by
      rw [Nat.mul_add, ← Nat.add_assoc, Nat.mul_comm d n, tooth_mul_period]) 1
    simpa only [Nat.mul_succ, ← Nat.add_assoc] using h
  rw [abs_le]
  constructor
  · have h : (∑ k ∈ range n, ∑ i ∈ range d, tooth n (x+d*k+i)) ≤
        ∑ k ∈ range n, ∑ _i ∈ range d, (tooth n (x+d*k) + (d : ℝ)) := by
      refine sum_le_sum (fun k _ => sum_le_sum fun i hi => ?_)
      have hi' : (i : ℝ) ≤ d := by exact_mod_cast (mem_range.mp hi).le
      exact (tooth_step _ _ _).trans (add_le_add_right hi' _)
    rw [zero_blocks n x d hn] at h
    simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_add_distrib] at h
    apply le_of_mul_le_mul_left _ hd'
    linarith
  · have h : (∑ k ∈ range n, ∑ _i ∈ range d, tooth n (x+d*k+d)) ≤
        ∑ k ∈ range n, ∑ i ∈ range d, (tooth n (x+d*k+i) + (d : ℝ)) := by
      refine sum_le_sum (fun k _ => sum_le_sum fun i hi => ?_)
      have hi' := (mem_range.mp hi).le
      have step := tooth_step n (x+d*k+i) (d-i)
      rw [Nat.add_assoc (x+d*k), Nat.add_sub_of_le hi'] at step
      have hi'' : ((d-i : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d i
      linarith
    simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at h
    rw [H, zero_blocks n x d hn] at h
    apply le_of_mul_le_mul_left _ hd'
    linarith

private def wave (n t k : ℕ) : ℝ := tooth n (t+k^2)
private def total (n t : ℕ) : ℝ := ∑ k ∈ range n, wave n t k
private def corr (n i j : ℕ) : ℝ :=
  ∑ k ∈ range n, ∑ t ∈ range n, wave n t (k+i) * wave n t (k+j)

private theorem wave_period (n t k : ℕ) : wave n t (k+n) = wave n t k := by
  unfold wave
  rw [show t+(k+n)^2 = t+k^2+n*(2*k+n) by ring, tooth_mul_period]

private theorem corr_off (n i j : ℕ) (hn : 0 < n) (hij : i < j) :
    corr n i j ≤ (n : ℝ)^3 * (2*j) := by
  let d := 2*(j-i)
  let c := j^2-i^2
  have hd : 0 < d := by unfold d; omega
  have hd' : (d : ℝ) ≤ 2*j := by exact_mod_cast (show d ≤ 2*j by unfold d; omega)
  have he (k : ℕ) : (k+i)^2 + c + d*k = (k+j)^2 := by
    unfold c d
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hij.le
    rw [hv, Nat.add_sub_cancel_left, show (i+v)^2 = i^2+(2*i*v+v^2) by ring,
      Nat.add_sub_cancel_left]
    ring
  have hb (k : ℕ) :
      (∑ t ∈ range n, wave n t (k+i) * wave n t (k+j)) =
      ∑ t ∈ range n, tooth n t * tooth n (t+c+d*k) := by
    rw [← shift_sum n (fun t => tooth n t * tooth n (t+c+d*k))
        (fun t => by
          rw [tooth_period, Nat.add_right_comm t n c,
            Nat.add_right_comm (t+c) n (d*k), tooth_period]) ((k+i)^2)]
    refine sum_congr rfl (fun t _ => ?_)
    unfold wave
    rw [Nat.add_assoc t ((k+i)^2) c, Nat.add_assoc t (((k+i)^2)+c), he]
  unfold corr
  simp_rw [hb]
  rw [sum_comm]
  calc
    _ ≤ ∑ _t ∈ range n, (n : ℝ)*(n*d) := by
      refine sum_le_sum (fun t _ => ?_)
      rw [← mul_sum]
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul (tooth_abs n t hn) (linear_tooth n (t+c) d hn hd)
        (abs_nonneg _) (by positivity)
    _ = (n : ℝ)^3*d := by simp [nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd' (by positivity)

private theorem corr_bound (n H i j : ℕ) (hn : 0 < n) (hi : i < H) (hj : j < H) :
    corr n i j ≤ (if j = i then (n : ℝ)^4 else 0) + (n : ℝ)^3*(2*H) := by
  rcases lt_trichotomy i j with hij|hij|hij
  · simp only [hij.ne', ↓reduceIte, zero_add]
    apply (corr_off n i j hn hij).trans
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_le_mul_left 2 hj.le) (by positivity)
  · subst j
    simp only [↓reduceIte]
    apply le_add_of_le_of_nonneg _ (by positivity)
    unfold corr
    calc
      _ ≤ ∑ _k ∈ range n, ∑ _t ∈ range n, (n : ℝ)^2 := by
        refine sum_le_sum (fun k _ => sum_le_sum fun t _ => ?_)
        unfold wave
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (tooth_abs n _ hn) 2
      _ = _ := by simp [nsmul_eq_mul]; ring
  · simp only [hij.ne, ↓reduceIte, zero_add]
    have e : corr n i j = corr n j i := by
      unfold corr
      exact sum_congr rfl (fun k _ => sum_congr rfl fun t _ => mul_comm _ _)
    rw [e]
    apply (corr_off n j i hn hij).trans
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_le_mul_left 2 hi.le) (by positivity)

private theorem sq_bound (n : ℕ) (hn : 0 < n) (f : ℕ → ℝ) :
    (∑ k ∈ range n, f k)^2 ≤ (n : ℝ) * ∑ k ∈ range n, (f k)^2 := by
  let s := ∑ k ∈ range n, f k
  have h : 0 ≤ ∑ k ∈ range n, ((n : ℝ)*f k - s)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq, mul_pow, sum_add_distrib, sum_sub_distrib, sum_const,
    card_range, nsmul_eq_mul, ← sum_mul, ← mul_sum] at h
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by exact_mod_cast hn)
  unfold s at h
  linarith

private def blockWave (n H t k : ℕ) : ℝ :=
  ∑ i ∈ range H, wave n t (k+i)

private theorem mean_square (n H : ℕ) (hn : 0 < n) :
    (H : ℝ)^2 * (∑ t ∈ range n, (total n t)^2) ≤
       (H : ℝ)*n^5 + 2*(H : ℝ)^3*n^4 := by
  have hsum (t : ℕ) :
      (∑ k ∈ range n, blockWave n H t k) = (H : ℝ)*total n t := by
    unfold blockWave total
    rw [sum_comm]
    simp_rw [shift_sum n _ (wave_period n t)]
    simp [nsmul_eq_mul]
  have hmain (t : ℕ) : (H:ℝ)^2 * (total n t)^2 ≤
      (n:ℝ) * ∑ k ∈ range n, (blockWave n H t k)^2 := by
    rw [← mul_pow, ← hsum]
    exact sq_bound n hn _
  have h := sum_le_sum (s := range n) fun t _ => hmain t
  rw [← mul_sum, ← mul_sum] at h
  apply h.trans
  have he : (∑ t ∈ range n, ∑ k ∈ range n, (blockWave n H t k)^2) =
      ∑ i ∈ range H, ∑ j ∈ range H, corr n i j := by
    unfold blockWave corr
    simp only [sq, sum_mul_sum]
    rw [sum_comm]
    simp_rw [show ∀ k, (∑ t ∈ range n, ∑ i ∈ range H, ∑ j ∈ range H,
        wave n t (k+i)*wave n t (k+j)) =
        ∑ i ∈ range H, ∑ j ∈ range H, ∑ t ∈ range n, wave n t (k+i)*wave n t (k+j)
        from fun k => by
          rw [sum_comm]
          exact sum_congr rfl fun i _ => sum_comm]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  rw [he]
  have hc := sum_le_sum (s := range H) fun i hi => sum_le_sum (s := range H) fun j hj =>
    corr_bound n H i j hn (mem_range.mp hi) (mem_range.mp hj)
  apply (mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ n)).trans
  simp only [sum_add_distrib, sum_ite_eq', sum_const, card_range, nsmul_eq_mul]
  rw [sum_congr rfl (g := fun _ : ℕ => (n:ℝ)^4) (fun i hi => by simp only [hi, ↓reduceIte])]
  simp only [sum_const, card_range, nsmul_eq_mul]
  exact le_of_eq (by ring)

private theorem total_period (n t : ℕ) : total n (t+n) = total n t := by
  unfold total wave
  exact sum_congr rfl (fun k _ => by rw [Nat.add_right_comm t n, tooth_period])

private theorem total_step (n t h : ℕ) :
    total n (t+h) ≤ total n t + (n:ℝ)*h := by
  have e : (∑ k ∈ range n, wave n (t+h) k) ≤
      ∑ k ∈ range n, (wave n t k + (h : ℝ)) := by
    refine sum_le_sum fun k _ => ?_
    unfold wave
    rw [Nat.add_right_comm t h]
    exact tooth_step n _ _
  unfold total
  simpa only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] using e

/-- A peak cannot decay in both directions at once. -/
private theorem point_bound (n : ℕ) (hn : 0 < n) :
    |total n 0|^3 ≤ 8*(n:ℝ) * ∑ t ∈ range n, (total n t)^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let A := |total n 0|
  let m := ⌈A/(2*n)⌉₊
  have hA : 0 ≤ A := abs_nonneg _
  have htop : A ≤ (n:ℝ)*n := by
    unfold A total
    apply (abs_sum_le_sum_abs _ _).trans
    have h := sum_le_sum (s := range n) fun k _ => tooth_abs n (0+k^2) hn
    simpa only [sum_const, card_range, nsmul_eq_mul, wave] using h
  have hm : m ≤ n := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hceil : A ≤ (m:ℝ)*(2*n) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have hlt (u : ℕ) (hu : u < m) : (n:ℝ)*u ≤ A/2 := by
    have h : (u:ℝ) < A/(2*n) := Nat.lt_ceil.mp hu
    rw [lt_div_iff₀ (by positivity)] at h
    linarith
  have local_bound : ∃ s : ℕ, ∀ u < m, A/2 ≤ |total n (u+s)| := by
    rcases le_total (total n 0) 0 with ha | ha
    · refine ⟨0, fun u hu => ?_⟩
      have h := total_step n 0 u
      rw [Nat.zero_add] at h
      rw [Nat.add_zero]
      apply le_trans _ (neg_le_abs _)
      have e : A = -total n 0 := abs_of_nonpos ha
      linarith [hlt u hu]
    · refine ⟨n+1-m, fun u hu => ?_⟩
      have h := total_step n (u+(n+1-m)) (m-1-u)
      rw [show u+(n+1-m)+(m-1-u) = 0+n by omega, total_period] at h
      apply le_trans _ (le_abs_self _)
      have e : A = total n 0 := abs_of_nonneg ha
      linarith [hlt (m-1-u) (by omega)]
  obtain ⟨s,hs⟩ := local_bound
  have hsum : (m:ℝ)*(A/2)^2 ≤ ∑ t ∈ range n, (total n t)^2 := by
    rw [← shift_sum n (fun t => (total n t)^2) (fun t => by rw [total_period]) s]
    calc
      _ = ∑ _u ∈ range m, (A/2)^2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ u ∈ range m, (total n (u+s))^2 := by
        refine sum_le_sum fun u hu => ?_
        rw [← sq_abs (total _ _)]
        exact pow_le_pow_left₀ (by positivity) (hs u (mem_range.mp hu)) 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun _ _ _ => sq_nonneg _)
  change A^3 ≤ _
  linarith [mul_le_mul_of_nonneg_right hceil (sq_nonneg A),
    mul_le_mul_of_nonneg_left hsum hn'.le]

/-- Finite inequality. Taking H near √n gives an elementary discrepancy
bound of order n^(-1/6) for this centered first moment. -/
theorem squareResidues_cubic (n H : ℕ) (hn : 0 < n) (hH : 0 < H) :
    (|(squareResidues n : ℝ) - (n:ℝ)*(n-1)/2| / (n:ℝ)^2)^3 ≤
      8/(H:ℝ) + 16*(H:ℝ)/n := by
  have ht : total n 0 = (squareResidues n : ℝ) - (n:ℝ)*(n-1)/2 := by
    simp only [total, wave, tooth, squareResidues, Nat.zero_add, sum_sub_distrib,
      sum_const, card_range, nsmul_eq_mul, Nat.cast_sum]
    ring
  rw [← ht]
  have h := point_bound n hn
  have b := mean_square n H hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hH' : (0:ℝ) < H := by exact_mod_cast hH
  have he : (H:ℝ)^2 * |total n 0|^3 ≤ 8*n*((H:ℝ)*n^5 + 2*(H:ℝ)^3*n^4) := by
    linarith [mul_le_mul_of_nonneg_left h (sq_nonneg (H:ℝ)),
      mul_le_mul_of_nonneg_left b (show (0:ℝ) ≤ 8*n by positivity)]
  field_simp
  have h' := le_of_mul_le_mul_left (a := (H:ℝ)) (b := (H:ℝ)*|total n 0|^3)
    (c := 8*(n:ℝ)^6 + 16*(H:ℝ)^2*n^5) (by linarith) hH'
  linarith

private theorem centered_limit :
    Tendsto (fun n : ℕ =>
      ((squareResidues n : ℝ) - (n:ℝ)*(n-1)/2) / (n:ℝ)^2) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨H,hH⟩ := exists_nat_gt (16/ε^3)
  have hh : (0:ℝ) < H := lt_trans (by positivity) hH
  obtain ⟨N,hN⟩ := exists_nat_gt (32*(H:ℝ)/ε^3)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (32*(H:ℝ)/ε^3) < n :=
    hN.trans_le (by exact_mod_cast hn)
  have hp : (0:ℝ) < n := lt_trans (by positivity) hn'
  have h := squareResidues_cubic n H (by exact_mod_cast hp) (by exact_mod_cast hh)
  have h1 : 8/(H:ℝ) < ε^3/2 := by
    rw [div_lt_iff₀ hh]
    rw [div_lt_iff₀ (by positivity)] at hH
    linarith
  have h2 : 16*(H:ℝ)/n < ε^3/2 := by
    rw [div_lt_iff₀ hp]
    rw [div_lt_iff₀ (by positivity)] at hn'
    linarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg (sq_nonneg (n:ℝ))]
  by_contra! hbad
  have h3 := pow_le_pow_left₀ hε.le hbad 3
  linarith

/-- The mean of the normalized square residues tends to one half along
all positive integers, including nonsquarefree moduli. -/
theorem squareResidues_limit :
    Tendsto (fun n : ℕ => (squareResidues n : ℝ) / (n:ℝ)^2) atTop (𝓝 (1/2)) := by
  have h := centered_limit.add
    ((tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)) |>.div_const 2)
  rw [sub_zero,zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  field_simp
  ring

end
end Principia.MathDB.Problem357173
