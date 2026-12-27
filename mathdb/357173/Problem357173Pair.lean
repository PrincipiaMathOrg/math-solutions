import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two floor sums in Garcia's Conjecture 6.6

A finite unfolding for every n ≥ 4, without primality. All quantities in the main
identity are natural numbers. The endpoint term counts exact squares.
The class-number evaluation of the complete residue sum is separate.
-/
namespace Principia.MathDB.Problem357173

open Finset

/-- The first sum, written with the index starting at zero. -/
def firstFloors (p M : ℕ) := ∑ m ∈ range M, Nat.sqrt ((m+1)*p)

/-- For a natural radicand D, this quotient is the floor of (1+√D)/2. -/
def secondFloors (p M : ℕ) :=
  ∑ m ∈ range M, (1 + Nat.sqrt (4*m*p + 3*p - 4)) / 2

/-- Sum of least nonnegative residues, including the term at zero. -/
def squareResidues (p : ℕ) := ∑ k ∈ range p, k^2 % p

/-- Positive square endpoints strictly below n. -/
def squareEndpoints (p n : ℕ) :=
  ∑ j ∈ range n, if 0 < j ∧ p ∣ j^2 then 1 else 0

private lemma count_lt (a b : ℕ) (h : a ≤ b) :
    (∑ i ∈ range b, if i < a then 1 else 0 : ℕ) = a := by
  induction b, h using Nat.le_induction with
  | base =>
    have h' : (∑ i ∈ range a, if i < a then 1 else 0 : ℕ) =
        ∑ _i ∈ range a, (1 : ℕ) :=
      sum_congr rfl (by intro i hi; simp [mem_range.mp hi])
    simpa using h'
  | succ b hb ih => simp only [sum_range_succ, ih, not_lt.mpr hb, ↓reduceIte, add_zero]

private lemma count_start (a b : ℕ) (h : a ≤ b) :
    (∑ i ∈ range b, if a ≤ i then 1 else 0 : ℕ) + a = b := by
  have e := count_lt a b h
  conv_lhs => rhs; rw [← e]
  rw [← sum_add_distrib]
  have h' : (∑ i ∈ range b, ((if a ≤ i then 1 else 0) + (if i < a then 1 else 0)) : ℕ)
      = ∑ _i ∈ range b, (1 : ℕ) := by
    refine sum_congr rfl ?_
    intro i _
    split_ifs <;> omega
  simpa using h'

/-- This is the truncation used in the question. -/
theorem floor_index (n p : ℕ) (hn : 4 ≤ n) (hp : p+1 = 4*n) :
    n^2 / p = n / 4 := by
  have e := Nat.mod_add_div n 4
  have b := Nat.mod_lt n (show 0 < 4 by decide)
  apply Nat.div_eq_of_lt_le
  · nlinarith [Nat.zero_le (n % 4 * n)]
  · nlinarith [Nat.mul_le_mul_right n (show n % 4 ≤ 3 by omega)]

private lemma odd_test (n p m j : ℕ) (_hn : 4 ≤ n) (hp : p+1 = 4*n) :
    j < (1 + Nat.sqrt (4*m*p + 3*p - 4)) / 2 ↔
      j^2 + j + n < (m+1)*p := by
  have h : 4 ≤ 4*m*p + 3*p := by omega
  have eq : j < (1 + Nat.sqrt (4*m*p + 3*p - 4)) / 2 ↔
      2*j + 1 ≤ Nat.sqrt (4*m*p + 3*p - 4) := by omega
  rw [eq, Nat.le_sqrt]
  have hs := Nat.sub_add_cancel h
  constructor <;> intro he <;> nlinarith

private lemma even_test (j m p : ℕ) :
    j < Nat.sqrt ((m+1)*p) + 1 ↔ j^2 ≤ (m+1)*p := by
  rw [Nat.lt_succ_iff, Nat.le_sqrt]
  simp [pow_two]

private lemma rows (n p M : ℕ) (hn : 4 ≤ n) (hp : p+1 = 4*n)
    (hM : M = n / 4) :
    firstFloors p M + secondFloors p M + M =
      ∑ j ∈ range n, ∑ m ∈ range M,
        ((if j^2 ≤ (m+1)*p then 1 else 0) +
         (if j^2+j+n < (m+1)*p then 1 else 0)) := by
  have hMp : M*p < n^2 := by
    have h0 : 0 < M := by omega
    have h4 : 4*M ≤ n := by omega
    nlinarith [Nat.mul_le_mul_right n h4]
  unfold firstFloors secondFloors
  rw [sum_comm]
  have ones : (∑ _m ∈ range M, (1 : ℕ)) = M := by simp
  conv_lhs => rhs; rw [← ones]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro m hm
  have hmn : (m+1)*p < n^2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right p (mem_range.mp hm)) hMp
  have hb : Nat.sqrt ((m+1)*p) + 1 ≤ n :=
    Nat.sqrt_lt.mpr (by simpa only [pow_two] using hmn)
  have ht : (1 + Nat.sqrt (4*m*p + 3*p - 4)) / 2 ≤ n := by
    apply le_of_not_gt
    rw [odd_test n p m n hn hp]
    omega
  rw [sum_add_distrib]
  simp_rw [← even_test, ← odd_test n p m _ hn hp]
  rw [count_lt _ _ hb, count_lt _ _ ht]
  omega

private lemma count_strict (z M p : ℕ) (hp : 0 < p) (hz : z/p ≤ M) :
    (∑ m ∈ range M, if z < (m+1)*p then 1 else 0 : ℕ) + z/p = M := by
  simp_rw [← Nat.div_lt_iff_lt_mul hp, Nat.lt_succ_iff]
  exact count_start _ _ hz

private lemma count_closed (j M p : ℕ) (hp : 0 < p) (hj : j^2/p ≤ M) :
    (∑ m ∈ range M, if j^2 ≤ (m+1)*p then 1 else 0 : ℕ) + j^2/p =
      M + (if 0 < j ∧ p ∣ j^2 then 1 else 0) := by
  by_cases h : 0 < j ∧ p ∣ j^2
  · simp only [h, and_self, ↓reduceIte]
    have hdiv := Nat.mul_div_cancel' h.2
    have hpos : 0 < j^2/p := Nat.pos_of_ne_zero (by
      intro e
      rw [e, mul_zero] at hdiv
      nlinarith [h.1])
    have e (m : ℕ) : j^2 ≤ (m+1)*p ↔ j^2/p - 1 ≤ m := by
      have eq : j^2 ≤ (m+1)*p ↔ j^2/p ≤ m+1 := by
        conv_lhs => lhs; rw [← hdiv]
        rw [mul_comm (m+1) p, Nat.mul_le_mul_left_iff hp]
      rw [eq]
      omega
    simp_rw [e]
    have hc := count_start (j^2/p-1) M (by omega)
    omega
  · simp only [h, ↓reduceIte, add_zero]
    have e (m : ℕ) : j^2 ≤ (m+1)*p ↔ j^2 < (m+1)*p := by
      have ne : j^2 ≠ (m+1)*p := by
        intro eq
        apply h
        exact ⟨by nlinarith [show 0 < (m+1)*p by positivity],
          ⟨m+1, by rw [eq, mul_comm]⟩⟩
      omega
    simp_rw [e]
    exact count_strict _ _ _ hp hj

private lemma columns (n p M : ℕ) (hn : 4 ≤ n) (hp : p+1 = 4*n)
    (hM : M = n / 4) :
    firstFloors p M + secondFloors p M + M +
      (∑ j ∈ range n, (j^2 / p + (j^2+j+n) / p)) =
        2*n*M + squareEndpoints p n := by
  rw [rows n p M hn hp hM]
  unfold squareEndpoints
  have eM : (∑ _j ∈ range n, (2*M : ℕ)) = 2*n*M := by simp; ring
  rw [← eM, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j hj
  have hjn := mem_range.mp hj
  have h0 : 0 < p := by omega
  have he : n^2/p = M := (floor_index n p hn hp).trans hM.symm
  have ha : j^2 / p ≤ M := he ▸ Nat.div_le_div_right (show j^2 ≤ n^2 by nlinarith)
  have hb : (j^2 + j + n) / p ≤ M := by
    rw [← he]
    exact Nat.div_le_div_right (by nlinarith [Nat.mul_self_le_mul_self hjn])
  rw [sum_add_distrib]
  have hac := count_closed j M p h0 ha
  have hbc := count_strict _ M p h0 hb
  omega

private lemma mod_reflect (p k : ℕ) (hk : k ≤ p) :
    (p-k)^2 % p = k^2 % p := by
  have h : (p-k)^2 + (2*k)*p = k^2 + p*p := by
    have e := Nat.sub_add_cancel hk
    nlinarith [congrArg (fun t : ℕ => t^2) e, congrArg (fun t : ℕ => t*k) e]
  have e := congrArg (fun t => t % p) h
  simpa only [Nat.add_mul_mod_self_right] using e

private lemma double_half (n p : ℕ) (_hn : 4 ≤ n) (hp : p+1 = 4*n) :
    squareResidues p = 2 * (∑ k ∈ range (2*n), k^2 % p) := by
  let f := fun k : ℕ => k^2 % p
  have h0 : f p = 0 := by simp [f, pow_two]
  have hsym : (∑ k ∈ range (2*n), f (2*n+k)) = ∑ k ∈ range (2*n), f k := by
    rw [← sum_range_reflect f (2*n)]
    refine sum_congr rfl ?_
    intro k hk
    have hlt := mem_range.mp hk
    have h : 2*n+k = p-(2*n-1-k) := by omega
    rw [h]
    exact mod_reflect p _ (by omega)
  have hstep : (∑ k ∈ range (p+1), f k) = squareResidues p := by
    rw [sum_range_succ, h0, add_zero]
    rfl
  rw [← hstep, show p+1 = 2*n+2*n by omega, sum_range_add, hsym, two_mul (∑ k ∈ range (2*n), k^2 % p)]

private lemma matched_residues (n p : ℕ) (hn : 4 ≤ n) (hp : p+1 = 4*n) :
    squareResidues p = 2 * ∑ j ∈ range n, (j^2 % p + (j^2+j+n) % p) := by
  rw [double_half n p hn hp, two_mul n, sum_range_add, sum_add_distrib]
  congr 2
  rw [← sum_range_reflect (fun j => (n+j)^2 % p) n]
  refine sum_congr rfl ?_
  intro j hj
  have hlt := mem_range.mp hj
  have hs : n-1-j + (j+1) = n := by omega
  have h : (n+(n-1-j))^2 = j^2+j+n + (n-1-j)*p := by
    nlinarith [congrArg (fun t : ℕ => t^2) hs,
      congrArg (fun t : ℕ => t*(n-1-j)) hp]
  rw [h, Nat.add_mul_mod_self_right]

private lemma sum_quadratic (n : ℕ) :
    6 * (∑ j ∈ range n, (j^2 + (j^2+j+n))) + n = 4*n^3+3*n^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h : (∑ j ∈ range n, (j^2+(j^2+j+n.succ))) =
        (∑ j ∈ range n, (j^2+(j^2+j+n))) + n := by
      simp only [Nat.succ_eq_add_one, ← add_assoc]
      rw [sum_add_distrib]
      simp
    rw [h]
    nlinarith

private lemma division_sum (n p : ℕ) (hn : 4 ≤ n) (hp : p+1 = 4*n) :
    6*p*(∑ j ∈ range n, (j^2/p+(j^2+j+n)/p)) + 3*squareResidues p =
      p*n*(n+1) := by
  have h : p*(∑ j ∈ range n, (j^2/p+(j^2+j+n)/p)) +
      (∑ j ∈ range n, (j^2 % p+(j^2+j+n) % p)) =
      ∑ j ∈ range n, (j^2+(j^2+j+n)) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro j _
    rw [mul_add]
    have e := Nat.div_add_mod (j^2) p
    have e' := Nat.div_add_mod (j^2+j+n) p
    omega
  rw [matched_residues n p hn hp]
  nlinarith [sum_quadratic n, congrArg (fun a : ℕ => a*n*(n+1)) hp]

/-- Garcia's two sums in terms of one complete residue sum, with no assumption
on the prime factors of p. This is the unfolded identity with denominators
cleared. The relation p + 1 = 4*n avoids truncated subtraction. -/
theorem paired_residues (n p M : ℕ) (hn : 4 ≤ n) (hp : p+1 = 4*n)
    (hM : M = n^2/p) :
    6*p*(firstFloors p M + secondFloors p M + M) + p*n*(n+1) =
      12*n*p*M + 6*p*squareEndpoints p n + 3*squareResidues p := by
  have h := columns n p M hn hp (hM.trans (floor_index n p hn hp))
  have r := division_sum n p hn hp
  rw [← r]
  nlinarith [congrArg (fun x : ℕ => 6*p*x) h]

/-- The correction to the proposed estimate in each residue class of n.
The correction on the right is written using the complete residue sum
and the number of square endpoints, so the equality is entirely integral. -/
theorem paired_error (n p M : ℕ) (hn : 4 ≤ n) (hp : p+1 = 4*n)
    (hM : M = n^2/p) :
    12*p*(firstFloors p M + secondFloors p M) +
        2*p*(n%4)*(n-1) + 6*p + 3*p*(p-1) =
      4*p*(M*p+2*n) + 6*squareResidues p + 12*p*squareEndpoints p n := by
  have h := paired_residues n p M hn hp hM
  have he : n%4 + 4*M = n := by
    rw [hM, floor_index n p hn hp, Nat.mod_add_div]
  have e : 2*(n%4)*(n-1) + 6 + 3*(p-1) + 24*n*M =
      4*(M*p+2*n) + 12*M + 2*n*(n+1) := by
    have en : n-1+1 = n := by omega
    have ep : p-1+1 = p := by omega
    nlinarith [congrArg (fun x : ℕ => x*M) hp, congrArg (fun x : ℕ => x*n) he,
      congrArg (fun x : ℕ => x*(n%4)) en]
  nlinarith [congrArg (fun x : ℕ => p*x) e]

/-- Conditional algebraic interface. H denotes six times the weighted sum
of class numbers of orders. The residue formula and the count for the square
part d of p are hypotheses in this integer corollary. GarciaClass.lean
proves the unconditional real-valued formula. -/
theorem paired_correction_of_residue_formula (n p M d δ H : ℕ) (hn : 4 ≤ n)
    (hp : p+1 = 4*n) (hM : M = n^2/p)
    (hres : 6*squareResidues p + p*H + 3*p*d = 3*p^2)
    (hend : d = 4*squareEndpoints p n + 1 + 2*δ) :
    12*(firstFloors p M + secondFloors p M) + 2*(n%4)*(n-1) + 6*(1+δ) + H =
      4*(M*p+2*n) := by
  have h := paired_error n p M hn hp hM
  have ep : p-1+1 = p := by omega
  apply Nat.eq_of_mul_eq_mul_left (show 0 < p by omega)
  nlinarith [congrArg (fun t : ℕ => p*t) hend, congrArg (fun t : ℕ => p*t) ep]

/-! ## One floor sum and the half-interval reciprocity identity -/

private lemma quarter_columns (p h m : ℕ) (hp : 0 < p) (hh : h = p/2)
    (hm : m = p/4) :
    firstFloors p m + (∑ k ∈ range (h+1), k^2/p) = h*m + squareEndpoints p (h+1) := by
  have low : m*p < (h+1)^2 := by
    nlinarith [Nat.mul_le_mul_right p (show 4*m ≤ p by omega),
      Nat.pow_le_pow_left (show p ≤ 2*h+1 by omega) 2]
  have high : h^2/p ≤ m := by
    apply Nat.lt_succ_iff.mp
    rw [Nat.div_lt_iff_lt_mul hp]
    nlinarith [Nat.mul_le_mul_right p (show p < 4*(m+1) by omega),
      Nat.pow_le_pow_left (show 2*h ≤ p by omega) 2]
  have rows' : firstFloors p m + m =
      ∑ k ∈ range (h+1), ∑ i ∈ range m, if k^2 ≤ (i+1)*p then 1 else 0 := by
    rw [sum_comm]
    unfold firstFloors
    have one : (∑ _i ∈ range m, (1 : ℕ)) = m := by simp
    conv_lhs => rhs; rw [← one]
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i hi
    have hlt := lt_of_le_of_lt (Nat.mul_le_mul_right p (mem_range.mp hi)) low
    have hb : Nat.sqrt ((i+1)*p)+1 ≤ h+1 :=
      Nat.sqrt_lt.mpr (by simpa only [pow_two] using hlt)
    simp_rw [← even_test, count_lt _ _ hb]
  have he : firstFloors p m + m + (∑ k ∈ range (h+1), k^2/p) =
      ∑ k ∈ range (h+1), (m + if 0 < k ∧ p ∣ k^2 then 1 else 0) := by
    rw [rows', ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro k hk
    exact count_closed k m p hp ((Nat.div_le_div_right
      (Nat.pow_le_pow_left (Nat.lt_succ_iff.mp (mem_range.mp hk)) 2)).trans high)
  have hc : (∑ _k ∈ range (h+1), m) = h*m+m := by simp [add_mul]
  rw [sum_add_distrib, hc] at he
  unfold squareEndpoints
  omega

private lemma half_residues (p h : ℕ) (hp : 0 < p) (hh : h = p/2) :
    2 * (∑ k ∈ range (h+1), k^2 % p) =
      squareResidues p + (if p%4 = 2 then h else 0) := by
  let f := fun k : ℕ => k^2 % p
  have h0 : f p = 0 := by simp [f, pow_two]
  have hsym : (∑ k ∈ range (p-h), f (h+1+k)) = ∑ k ∈ range (p-h), f k := by
    rw [← sum_range_reflect f (p-h)]
    refine sum_congr rfl ?_
    intro k hk
    have hlt := mem_range.mp hk
    rw [show h+1+k = p-(p-h-1-k) by omega]
    exact mod_reflect p _ (by omega)
  have hstep : squareResidues p = (∑ k ∈ range (h+1), f k) + ∑ k ∈ range (p-h), f k := by
    rw [← hsym, ← sum_range_add, show h+1+(p-h) = p+1 by omega,
      sum_range_succ, h0, add_zero]
    rfl
  change 2 * (∑ k ∈ range (h+1), f k) = _
  rw [hstep]
  by_cases he : p-h = h+1
  · simp only [he, show p%4 ≠ 2 by omega, ↓reduceIte]
    omega
  · rw [show p-h = h by omega, sum_range_succ]
    by_cases ht : p%4 = 2
    · have e : h^2 = h + (p/4)*p := by
        rw [show h = 2*(p/4)+1 by omega]
        nlinarith [congrArg (fun t : ℕ => p/4*t) (show 4*(p/4)+2 = p by omega)]
      have hf : f h = h := by
        unfold f
        rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      simp only [ht, ↓reduceIte, hf]
      omega
    · have e : h^2 = (p/4)*p := by
        rw [show h = 2*(p/4) by omega]
        nlinarith [congrArg (fun t : ℕ => p/4*t) (show 4*(p/4) = p by omega)]
      have hf : f h = 0 := by simp [f, e]
      simp only [ht, ↓reduceIte, hf]
      omega

private lemma squares_sum (h : ℕ) :
    6*(∑ k ∈ range (h+1), k^2) = h*(h+1)*(2*h+1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ]
    nlinarith

/-- The quarter floor sum for every positive modulus. At the midpoint
there is a nonzero residue precisely when the modulus is 2 modulo 4. -/
theorem quarter_residues (p h m : ℕ) (hp : 0 < p) (hh : h = p/2) (hm : m = p/4) :
    6*p*firstFloors p m + h*(h+1)*(2*h+1) =
      6*p*(h*m+squareEndpoints p (h+1)) + 3*squareResidues p +
        3*(if p%4 = 2 then h else 0) := by
  have hq := quarter_columns p h m hp hh hm
  have hr := half_residues p h hp hh
  have hd : p*(∑ k ∈ range (h+1), k^2/p) + (∑ k ∈ range (h+1), k^2 % p) =
      ∑ k ∈ range (h+1), k^2 := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun k _ => Nat.div_add_mod (k^2) p)
  nlinarith [squares_sum h, congrArg (fun t : ℕ => 6*p*t) hq]

end Principia.MathDB.Problem357173
