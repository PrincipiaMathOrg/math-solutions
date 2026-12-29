import SixSource
import UpperDigits

/-!
We substitute x = 1 / (1 + y) and remove the common power of (1 - x).
The two homogeneous forms are each split by sign before extraction.
Every number in the sign test comes from the formula in SixSource.
-/
namespace WakhareSix

open Polynomial

def part (b : ℕ) (pos : Bool) (j : ℕ) : ℕ :=
  if pos then (zcoeff b j).toNat else (-zcoeff b j).toNat

def addUp (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => addUp f i + f i

theorem addUp_sum (f : ℕ → ℕ) (n : ℕ) : addUp f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [addUp]
  | succ n ih => rw [addUp, ih, Finset.sum_range_succ]

def code (b : ℕ) (pos : Bool) (y : ℕ) : ℕ :=
  let v := y + 1
  v ^ (b - 30) * (addUp (fun j => v ^ j) (61 - b)) ^ 31 *
    addUp (fun j => part b pos j * v ^ (b * (30 - j))) 31

noncomputable def form (b : ℕ) (pos : Bool) : ℕ[X] :=
  (X + 1) ^ (b - 30) * (∑ j ∈ Finset.range (61 - b), (X + 1) ^ j) ^ 31 *
    ∑ j ∈ Finset.range 31, C (part b pos j) * (X + 1) ^ (b * (30 - j))

set_option maxHeartbeats 1500000 in
theorem eval_form (b : ℕ) (pos : Bool) (y : ℕ) : (form b pos).eval y = code b pos y := by
  unfold form code
  rw [eval_mul, eval_mul, eval_pow, eval_add, eval_X, eval_one, eval_pow,
    eval_finsetSum, eval_finsetSum]
  simp only [eval_mul, eval_pow, eval_C, eval_add, eval_X, eval_one, addUp_sum]

def encoded (b : ℕ) (pos : Bool) : ℕ := code b pos (2 ^ 2048)

def fits (b : ℕ) (pos : Bool) : Prop :=
  code b pos 1 < 2 ^ 2048 ∧ encoded b pos < (2 ^ 2048) ^ (1830 + 1)

instance (b : ℕ) (pos : Bool) : Decidable (fits b pos) := by unfold fits; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem fits_all : fits 31 true ∧ fits 31 false ∧ fits 30 true ∧ fits 30 false := by
  decide +kernel

theorem degree_form {b : ℕ} {pos : Bool} (h : fits b pos) : (form b pos).natDegree ≤ 1830 := by
  apply degree_of_eval 2048
  · rw [eval_form]
    exact h.1
  · rw [eval_form]
    exact h.2

theorem block_form {b : ℕ} {pos : Bool} (h : fits b pos) (i : ℕ) :
    block 2048 (encoded b pos) i = (form b pos).coeff i := by
  rw [encoded, ← eval_form, block_coeff]
  rw [eval_form]
  exact h.1

end WakhareSix
