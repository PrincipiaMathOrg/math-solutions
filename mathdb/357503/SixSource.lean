import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace WakhareSix

/- Wakhare, arXiv:2312.14743v2, Conjecture 2, equation (1.3), with k=31. -/
noncomputable def hCoe (b j : ℕ) : ℝ :=
  ∑ v ∈ Finset.range (j + 1),
    (-1 : ℝ) ^ (j - v) * (Nat.choose 31 (j - v) : ℝ) *
      (Nat.choose (b * v + 31) 31 : ℝ) / (v + 1 : ℝ)

noncomputable def h (b : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 31, hCoe b j * x ^ (b * j)

noncomputable def poly (a x : ℝ) : ℝ :=
  31 * a * (1 - x ^ 30) ^ 31 * h 31 x -
    30 * (1 - x ^ 31) ^ 31 * h 30 x

def scale : ℕ := Nat.factorial 31

/- The quotient definition of choose reduces much faster than Pascal recursion
   when checking the large concrete coefficients. -/
def cchoose (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

theorem cchoose_eq_choose (n k : ℕ) : cchoose n k = Nat.choose n k := by
  simp [cchoose, Nat.choose_eq_descFactorial_div_factorial]

def zcoeff (b j : ℕ) : ℤ :=
  ∑ v ∈ Finset.range (j + 1),
    (-1 : ℤ) ^ (j - v) * (cchoose 31 (j - v) : ℤ) *
      (cchoose (b * v + 31) 31 : ℤ) * ((scale / (v + 1) : ℕ) : ℤ)

private theorem dvd_scale {v : ℕ} (hv : v < 31) : v + 1 ∣ scale := by
  exact Nat.dvd_factorial (Nat.succ_pos v) (Nat.succ_le_of_lt hv)

theorem scaled_coeff (b j : ℕ) (hj : j < 31) :
    (zcoeff b j : ℝ) = (scale : ℝ) * hCoe b j := by
  rw [zcoeff, hCoe, Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  have hvj : v ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
  have hv31 : v < 31 := lt_of_le_of_lt hvj hj
  have hdvd : v + 1 ∣ scale := dvd_scale hv31
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    Int.cast_neg, Int.cast_one, cchoose_eq_choose]
  rw [Nat.cast_div_charZero hdvd]
  simp only [Nat.cast_add, Nat.cast_one]
  ring

end WakhareSix
