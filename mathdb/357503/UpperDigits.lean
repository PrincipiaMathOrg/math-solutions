import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.Bitwise

/-!
A coefficient certificate for polynomials over the natural numbers.
Given a bound on the sum of the coefficients, one evaluation recovers
every coefficient by a shift and one remainder. All arithmetic is exact.
-/
namespace WakhareSix

open Polynomial

def block (w z i : ℕ) : ℕ := (z >>> (w * i)) % (2 ^ w)

theorem eval_split (P : ℕ[X]) (z : ℕ) :
    P.eval z = P.coeff 0 + z * P.divX.eval z := by
  calc
    P.eval z = eval z (X * P.divX + C (P.coeff 0)) := by
      rw [X_mul_divX_add]
    _ = _ := by rw [eval_add, eval_mul, eval_X, eval_C, add_comm]

theorem block_eq (w z i : ℕ) : block w z i = (z / (2 ^ w) ^ i) % (2 ^ w) := by
  rw [block, Nat.shiftRight_eq_div_pow, pow_mul]

theorem block_coeff (w : ℕ) (P : ℕ[X]) (h : P.eval 1 < 2 ^ w) (i : ℕ) :
    block w (P.eval (2 ^ w)) i = P.coeff i := by
  induction i generalizing P with
  | zero =>
    rw [eval_split P 1, one_mul] at h
    rw [block_eq, pow_zero, Nat.div_one, eval_split, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  | succ i ih =>
    rw [eval_split P 1, one_mul] at h
    have hd : P.divX.eval 1 < 2 ^ w := by omega
    have hc : P.coeff 0 < 2 ^ w := by omega
    have hv := ih P.divX hd
    rw [block_eq, coeff_divX] at hv
    rw [block_eq, pow_succ', ← Nat.div_div_eq_div_mul, eval_split,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hc, zero_add, hv]

theorem block_vanishes (w n z i : ℕ) (hz : z < (2 ^ w) ^ (n + 1)) (hi : n < i) :
    block w z i = 0 := by
  have hp : (2 ^ w : ℕ) ≥ 1 := Nat.one_le_pow _ _ (by decide)
  have hzi : z < (2 ^ w) ^ i := hz.trans_le (Nat.pow_le_pow_right hp hi)
  rw [block_eq, Nat.div_eq_of_lt hzi, Nat.zero_mod]

theorem degree_of_eval (w n : ℕ) (P : ℕ[X]) (h : P.eval 1 < 2 ^ w)
    (hz : P.eval (2 ^ w) < (2 ^ w) ^ (n + 1)) : P.natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => ?_)
  rw [← block_coeff w P h]
  exact block_vanishes w n _ i hz hi

end WakhareSix
