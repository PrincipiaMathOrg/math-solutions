import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Small certificates for cyclotomic products

Integer coefficient lists are in increasing degree. Their operations
allow trailing zeroes. The interpretation takes values in the ordinary
polynomial ring and every calculation below is checked by the kernel.
-/

namespace CycloData
open Polynomial

noncomputable def reprPoly : List ℤ → ℤ[X]
  | [] => 0
  | x :: xs => C x + X * reprPoly xs

def atIndex (f : List ℤ) (j : ℕ) : ℤ := (f[j]?).getD 0

theorem repr_coeff (f : List ℤ) (j : ℕ) :
    (reprPoly f).coeff j = atIndex f j := by
  induction f generalizing j with
  | nil => simp [reprPoly, atIndex]
  | cons a f ih =>
    cases j with
    | zero => simp [reprPoly, atIndex]
    | succ j =>
      rw [reprPoly, coeff_add, coeff_X_mul, coeff_C, ih]
      simp [atIndex]

def plus : List ℤ → List ℤ → List ℤ
  | [], g => g
  | f, [] => f
  | a :: f, b :: g => (a + b) :: plus f g

def times : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: f, g => plus (g.map (a * ·)) (0 :: times f g)

def multiplyAll : List (List ℤ) → List ℤ
  | [] => [1]
  | f :: fs => times f (multiplyAll fs)

theorem repr_plus (f g : List ℤ) :
    reprPoly (plus f g) = reprPoly f + reprPoly g := by
  induction f generalizing g with
  | nil => simp [plus, reprPoly]
  | cons a f ih =>
    cases g with
    | nil => simp [plus, reprPoly]
    | cons b g =>
      simp only [plus, reprPoly, ih, map_add, mul_add]
      ac_rfl

theorem repr_scale (a : ℤ) (g : List ℤ) :
    reprPoly (g.map (a * ·)) = C a * reprPoly g := by
  induction g with
  | nil => simp [reprPoly]
  | cons b g ih =>
    simp only [List.map_cons, reprPoly, ih, map_mul, mul_add]
    rw [mul_left_comm X]

theorem repr_times (f g : List ℤ) :
    reprPoly (times f g) = reprPoly f * reprPoly g := by
  induction f with
  | nil => simp [times, reprPoly]
  | cons a f ih =>
    rw [times, repr_plus, repr_scale, reprPoly, ih, reprPoly]
    simp only [map_zero, zero_add, add_mul, mul_assoc]

theorem repr_multiplyAll (fs : List (List ℤ)) :
    reprPoly (multiplyAll fs) = (fs.map reprPoly).prod := by
  induction fs with
  | nil => simp [multiplyAll, reprPoly]
  | cons f fs ih => simp only [multiplyAll, List.map_cons, List.prod_cons, repr_times, ih]

theorem repr_shift (n : ℕ) (f : List ℤ) :
    reprPoly (List.replicate n 0 ++ f) = X^n * reprPoly f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, reprPoly, ih, pow_succ']
    simp [mul_assoc]

def xm1 (n : ℕ) : List ℤ := (-1) :: (List.replicate (n-1) 0 ++ [1])

theorem repr_xm1 {n : ℕ} (hn : 0 < n) : reprPoly (xm1 n) = X^n - 1 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [xm1, Nat.succ_sub_one, reprPoly, repr_shift, pow_succ']
    simp [reprPoly, sub_eq_add_neg, add_comm]

end CycloData
