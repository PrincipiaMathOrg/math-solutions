import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Strict log-concavity of coherent path lengths on the second hypersimplex

MathDB 405093, Task 3. The input is the three-class recurrence in Proposition 5.4
of G. Poullot, "Vertices of the monotone path polytopes of hypersimplices",
arXiv:2411.14102v3. It includes the compatibility condition. We prove the
coefficient assertion of Conjecture 6.2 (also Juhnke, OWR 2/2026, Conjecture 5).

In the namespace below, row m stores the three original polynomials at d=m+4.
The principal theorems are poullot for every coefficient and poullot_strict
for the central lengths from 3 through floor (3(d-1)/2), endpoints included.
The geometric enumeration itself is taken from the paper.

The recursion depth accommodates the expanded finite polynomial identities.
The monomial witnesses used for strictness are entries of those same tables.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Principia.MathDB.P405093

/-!
The two indeterminates and complete homogeneous polynomials for the
Schur certificate of Poullot's coherent-path recurrence (MathDB 405093).
-/

namespace Coherent
open Polynomial
noncomputable section

abbrev R := Polynomial (Polynomial ℤ)

def x : R := Polynomial.X
def y : R := Polynomial.C Polynomial.X

def h : ℕ → R
  | 0 => 1
  | 1 => x + y
  | n + 2 => (x + y) * h (n + 1) - (x * y) * h n

end
end Coherent

namespace Coherent
open Polynomial
noncomputable section
private theorem h_zero : h 0 = 1 := rfl
private theorem h_one : h 1 = x + y := rfl
private theorem h_step (n : ℕ) :
    h (n + 2) = (x + y) * h (n + 1) - (x * y) * h n := rfl

theorem h_product_step (a b : ℕ) :
    h (a + 1) * h (b + 1) = h (a + b + 2) + (x * y) * h a * h b := by
  induction b using Nat.twoStepInduction with
  | zero =>
      change h (a + 1) * h 1 = h (a + 2) + (x * y) * h a * h 0
      rw [h_one, h_zero, h_step a]
      ring
  | one =>
      change h (a + 1) * h 2 = h (a + 3) + (x * y) * h a * h 1
      rw [show a + 3 = (a + 1) + 2 by omega, h_step (a + 1), h_step a]
      change h (a + 1) * ((x + y) * h 1 - (x * y) * h 0) =
        (x + y) * ((x + y) * h (a + 1) - (x * y) * h a) -
          (x * y) * h (a + 1) + (x * y) * h a * h 1
      rw [h_one, h_zero]
      ring
  | more b ih0 ih1 =>
      rw [show b + 2 + 1 = (b + 1) + 2 by omega, h_step (b + 1),
        show a + (b + 2) + 2 = (a + b + 2) + 2 by omega,
        h_step (a + b + 2), h_step b]
      have hj : a + (b + 1) + 2 = a + b + 2 + 1 := by omega
      have hb : b + 1 + 1 = b + 2 := by omega
      rw [hj, hb] at ih1
      rw [h_step b] at ih1
      linear_combination (x + y) * ih1 - (x * y) * ih0

theorem h_alternant (n : ℕ) :
    (x - y) * h n = x ^ (n + 1) - y ^ (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero =>
      simp [h_zero]
  | one =>
      simp only [h_one]
      ring
  | more n ih0 ih1 =>
      calc
        (x - y) * h (n + 2) =
            (x + y) * ((x - y) * h (n + 1)) -
              (x * y) * ((x - y) * h n) := by rw [h_step]; ring
        _ = (x + y) * (x ^ (n + 2) - y ^ (n + 2)) -
              (x * y) * (x ^ (n + 1) - y ^ (n + 1)) := by rw [ih0, ih1]
        _ = x ^ (n + 2 + 1) - y ^ (n + 2 + 1) := by
              simp only [pow_succ]
              ring

inductive Good : R → Prop
  | zero : Good 0
  | atom (a b : ℕ) : Good (h a * (x * y) ^ b)
  | add {p q : R} : Good p → Good q → Good (p + q)

namespace Good

theorem one : Good (1 : R) := by simpa [h_zero] using atom 0 0

theorem h (n : ℕ) : Good (Coherent.h n) := by
  simpa using atom n 0

theorem t : Good (x * y) := by
  simpa [h_zero] using atom 0 1

theorem nat (n : ℕ) : Good (n : R) := by
  induction n with
  | zero => simpa using zero
  | succ n ih => simpa [Nat.cast_succ] using add ih one

theorem t_mul {p : R} (hp : Good p) : Good ((x * y) * p) := by
  induction hp with
  | zero => simpa using zero
  | atom a b =>
      convert atom a (b + 1) using 1
      simp only [pow_succ]
      ring
  | add hp hq ihp ihq =>
      rw [mul_add]
      exact add ihp ihq

theorem t_pow_mul {p : R} (b : ℕ) (hp : Good p) :
    Good ((x * y) ^ b * p) := by
  induction b with
  | zero => simpa using hp
  | succ b ih =>
      rw [pow_succ, mul_assoc]
      simpa only [mul_assoc, mul_comm, mul_left_comm] using t_mul ih

theorem h_mul_h : ∀ a c : ℕ, Good (Coherent.h a * Coherent.h c) := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
      intro c
      cases a with
      | zero => simpa [h_zero] using h c
      | succ a =>
          cases c with
          | zero => simpa [h_zero] using h (a + 1)
          | succ c =>
              rw [h_product_step a c]
              apply add
              · exact h (a + c + 2)
              · simpa only [mul_assoc] using t_mul (ih a (Nat.lt_succ_self a) c)

theorem atom_mul {q : R} (hq : Good q) (a b : ℕ) :
    Good ((Coherent.h a * (x * y)^b) * q) := by
  induction hq with
  | zero => simpa using zero
  | atom c d =>
      have hh := h_mul_h a c
      have hs := t_pow_mul (b + d) hh
      convert hs using 1
      simp only [pow_add]
      ring
  | add hp hq ihp ihq =>
      rw [mul_add]
      exact add ihp ihq

theorem mul {p q : R} (hp : Good p) (hq : Good q) : Good (p * q) := by
  induction hp with
  | zero => simpa using zero
  | atom a b => exact atom_mul hq a b
  | add hp hq' ihp ihq =>
      rw [add_mul]
      exact add ihp ihq

theorem pow {p : R} (hp : Good p) (n : ℕ) : Good (p ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih =>
      rw [pow_succ]
      exact mul ih hp

end Good

def bic (p : R) (i j : ℕ) : ℤ := (p.coeff i).coeff j

private theorem bic_add (p q : R) (i j : ℕ) :
    bic (p + q) i j = bic p i j + bic q i j := by
  simp [bic]

private theorem bic_sub (p q : R) (i j : ℕ) :
    bic (p - q) i j = bic p i j - bic q i j := by
  simp [bic]

private theorem bic_monomial (i j u v : ℕ) :
    bic (x ^ i * y ^ j) u v =
      if u = i then (if v = j then 1 else 0) else 0 := by
  have hy : y ^ j = (C ((X : Polynomial ℤ) ^ j) : R) := by simp [y]
  rw [hy]
  change bic ((X : R) ^ i * C ((X : Polynomial ℤ) ^ j)) u v = _
  rw [mul_comm, bic]
  simp only [coeff_C_mul_X_pow]
  by_cases hu : u = i <;> simp [hu, coeff_X_pow, eq_comm]

private theorem bic_alt (p : R) (k : ℕ) :
    bic ((x - y) * p) (k + 2) (k + 1) =
      bic p (k + 1) (k + 1) - bic p (k + 2) k := by
  rw [sub_mul, bic_sub]
  unfold bic x y
  simp only [coeff_X_mul, coeff_C_mul, coeff_X_mul]

private theorem bic_atom_alt (a b k : ℕ) :
    0 ≤ bic ((x - y) * (h a * (x * y)^b)) (k + 2) (k + 1) := by
  have hh : (x - y) * (h a * (x * y)^b) =
      x ^ (a + b + 1) * y ^ b - x ^ b * y ^ (a + b + 1) := by
    calc
      _ = ((x - y) * h a) * (x * y)^b := by ring
      _ = (x ^ (a + 1) - y ^ (a + 1)) * (x * y)^b := by rw [h_alternant]
      _ = x ^ (a + b + 1) * y ^ b - x ^ b * y ^ (a + b + 1) := by
        simp only [mul_pow, pow_add]
        ring
  rw [hh, bic_sub, bic_monomial, bic_monomial]
  split_ifs <;> omega

theorem Good.alt_nonneg {p : R} (hp : Good p) (k : ℕ) :
    0 ≤ bic ((x - y) * p) (k + 2) (k + 1) := by
  induction hp with
  | zero => simp [bic]
  | atom a b => exact bic_atom_alt a b k
  | add hp hq ihp ihq =>
      rw [mul_add, bic_add]
      exact add_nonneg ihp ihq

private theorem bic_fprod (f : Polynomial ℤ) (i j : ℕ) :
    bic ((f.map (Polynomial.C : ℤ →+* Polynomial ℤ)) * Polynomial.C f) i j =
      f.coeff i * f.coeff j := by
  simp [bic, coeff_mul_C, coeff_map]

theorem coeff_log_concave (f : Polynomial ℤ)
    (hf : Good ((f.map (Polynomial.C : ℤ →+* Polynomial ℤ)) * Polynomial.C f))
    (k : ℕ) : f.coeff k * f.coeff (k + 2) ≤ f.coeff (k + 1) ^ 2 := by
  have hn := Good.alt_nonneg hf k
  rw [bic_alt, bic_fprod, bic_fprod] at hn
  nlinarith

/-- A surviving determinant monomial witnesses strict log-concavity. -/
theorem coeff_strict (f : Polynomial ℤ) (k : ℕ)
    (hf : Good ((f.map (Polynomial.C : ℤ →+* Polynomial ℤ)) * Polynomial.C f -
      (x * y) ^ (k + 1))) :
    f.coeff k * f.coeff (k + 2) < f.coeff (k + 1) ^ 2 := by
  have hn := Good.alt_nonneg hf k
  rw [mul_sub, bic_sub, bic_alt, bic_fprod, bic_fprod, bic_alt, mul_pow,
    bic_monomial, bic_monomial] at hn
  simp at hn
  nlinarith

end
end Coherent

/-!
The symmetric square of the transfer matrix in the basis (B, W, U, Q).
The matrix called N in the note acts by step. Its entries need not be positive.
-/

namespace Coherent
noncomputable section

structure Col where
  b : R
  w : R
  u : R
  q : R

theorem Col.equal {v w : Col} (hb : v.b = w.b) (hw : v.w = w.w)
    (hu : v.u = w.u) (hq : v.q = w.q) : v = w := by
  cases v
  cases w
  simp_all

def plus (v w : Col) : Col := ⟨v.b+w.b, v.w+w.w, v.u+w.u, v.q+w.q⟩

def scale (r : R) (v : Col) : Col := ⟨r*v.b, r*v.w, r*v.u, r*v.q⟩

def step (v : Col) : Col :=
  let s := x + y
  let t := x * y
  let a := 1 + s + t
  ⟨(2*s + 4*t)*v.b + (s+4*t)*v.w + (s^2 - 2*t + 2*t*s)*v.u + t*v.q,
   t*v.b + (2*s + 3*t)*v.w + t*a*v.u + (s+t)*v.q,
   (1+s+2*t)*v.b + (t-1)*v.w + (s+t)*v.u - v.q,
   t*a*v.b + s*a*v.w + 2*t*a*v.u + (s+t)*v.q⟩

def eB : Col := ⟨1,0,0,0⟩
def eW : Col := ⟨0,1,0,0⟩
def eU : Col := ⟨0,0,1,0⟩
def eQ : Col := ⟨0,0,0,1⟩
def Z : Col := ⟨0, x+y+x*y, -1, 0⟩
def S : Col := ⟨4,0,2,x*y⟩

def run : ℕ → Col → Col
  | 0, v => v
  | n+1, v => step (run n v)

theorem run_plus (k : ℕ) (v w : Col) :
    run k (plus v w) = plus (run k v) (run k w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [run, ih]
    generalize run k v = a
    generalize run k w = b
    apply Col.equal <;> simp only [step, plus] <;> ring

theorem run_scale (k : ℕ) (r : R) (v : Col) :
    run k (scale r v) = scale r (run k v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [run, ih]
    generalize run k v = a
    apply Col.equal <;> simp only [step, scale] <;> ring

theorem run_step (k : ℕ) (v : Col) : run k (step v) = run (k+1) v := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg step ih

/-- Each triple represents a nonnegative integral multiple of h_a (xy)^b. -/
def expand : List (ℕ × ℕ × ℕ) → R
  | [] => 0
  | (c,a,b)::xs => (c : R) * h a * (x*y)^b + expand xs

def tabulate (as bs cs ds zs : List (ℕ × ℕ × ℕ)) : Col :=
  ⟨expand as, expand bs + (x+y+x*y)*expand zs, expand cs - expand zs, expand ds⟩

def output (v : Col) : R :=
  let s := x + y
  let t := x * y
  (4+2*s+t)*v.b + (8+2*s)*v.w + (4*s+4*t)*v.u + 4*v.q

end
end Coherent

/-!
Integer identities for the five-generator certificate.
Each row is a list of (coefficient, Schur index, determinant power) triples.
The fifth list gives the multiplier of Z. All identities are proved by ring.
-/

namespace Coherent
noncomputable section

def dataS0 : Col :=
  tabulate
    [(4,0,0)]
    []
    [(2,0,0)]
    [(1,0,1)]
    []

private theorem checkS0_b : (run 0 S).b = dataS0.b := by
  simp only [run, S, dataS0, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem checkS0_w : (run 0 S).w = dataS0.w := by
  simp only [run, S, dataS0, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem checkS0_u : (run 0 S).u = dataS0.u := by
  simp only [run, S, dataS0, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem checkS0_q : (run 0 S).q = dataS0.q := by
  simp only [run, S, dataS0, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem certS0 : run 0 S = dataS0 :=
  Col.equal checkS0_b checkS0_w checkS0_u checkS0_q

def dataS1 : Col :=
  tabulate
    [(14,0,1), (1,0,2), (8,1,0), (4,1,1), (2,2,0)]
    [(6,0,1), (3,0,2), (3,1,1)]
    [(4,0,0), (9,0,1), (6,1,0)]
    [(8,0,1), (9,0,2), (9,1,1)]
    []

private theorem checkS1_b : (run 1 S).b = dataS1.b := by
  simp only [run, step, S, dataS1, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem checkS1_w : (run 1 S).w = dataS1.w := by
  simp only [run, step, S, dataS1, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem checkS1_u : (run 1 S).u = dataS1.u := by
  simp only [run, step, S, dataS1, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem checkS1_q : (run 1 S).q = dataS1.q := by
  simp only [run, step, S, dataS1, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem certS1 : run 1 S = dataS1 :=
  Col.equal checkS1_b checkS1_w checkS1_u checkS1_q

def dataS2 : Col :=
  tabulate
    [(12,0,1), (102,0,2), (25,0,3), (78,1,1), (60,1,2), (20,2,0),
      (40,2,1), (10,3,0)]
    [(4,0,1), (74,0,2), (28,0,3), (38,1,1), (52,1,2), (23,2,1)]
    [(18,0,1), (36,0,2), (5,0,3), (12,1,0), (39,1,1), (12,1,2),
      (16,2,0), (8,2,1), (2,3,0)]
    [(8,0,1), (86,0,2), (52,0,3), (1,0,4), (42,1,1), (91,1,2),
      (8,1,3), (40,2,1), (12,2,2), (5,3,1)]
    []

private theorem checkS2_b : (run 2 S).b = dataS2.b := by
  simp only [run, step, S, dataS2, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem checkS2_w : (run 2 S).w = dataS2.w := by
  simp only [run, step, S, dataS2, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem checkS2_u : (run 2 S).u = dataS2.u := by
  simp only [run, step, S, dataS2, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem checkS2_q : (run 2 S).q = dataS2.q := by
  simp only [run, step, S, dataS2, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem certS2 : run 2 S = dataS2 :=
  Col.equal checkS2_b checkS2_w checkS2_u checkS2_q

def dataS3 : Col :=
  tabulate
    [(288,0,2), (1012,0,3), (283,0,4), (1,0,5), (68,1,1), (957,1,2),
      (705,1,3), (18,1,4), (336,2,1), (582,2,2), (41,2,3), (52,3,0),
      (214,3,1), (33,3,2), (36,4,0), (12,4,1), (2,5,0)]
    [(180,0,2), (698,0,3), (222,0,4), (6,0,5), (28,1,1), (639,1,2),
      (522,1,3), (26,1,4), (166,2,1), (414,2,2), (40,2,3), (114,3,1),
      (27,3,2), (7,4,1)]
    [(12,0,1), (105,0,2), (331,0,3), (82,0,4), (76,1,1), (336,1,2),
      (206,1,3), (32,2,0), (162,2,1), (171,2,2), (46,3,0), (65,3,1),
      (12,4,0)]
    [(164,0,2), (742,0,3), (433,0,4), (36,0,5), (36,1,1), (625,1,2),
      (854,1,3), (156,1,4), (160,2,1), (624,2,2), (240,2,3), (167,3,1),
      (162,3,2), (42,4,1)]
    []

private theorem checkS3_b : (run 3 S).b = dataS3.b := by
  simp only [run, step, S, dataS3, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem checkS3_w : (run 3 S).w = dataS3.w := by
  simp only [run, step, S, dataS3, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem checkS3_u : (run 3 S).u = dataS3.u := by
  simp only [run, step, S, dataS3, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem checkS3_q : (run 3 S).q = dataS3.q := by
  simp only [run, step, S, dataS3, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem certS3 : run 3 S = dataS3 :=
  Col.equal checkS3_b checkS3_w checkS3_u checkS3_q

def dataS4 : Col :=
  tabulate
    [(184,0,2), (4798,0,3), (10026,0,4), (2845,0,5), (64,0,6), (2148,1,2),
      (11908,1,3), (7676,1,4), (504,1,5), (280,2,1), (5624,2,2), (7766,2,3),
      (1120,2,4), (1258,3,1), (3772,3,2), (1072,3,3), (136,4,0), (944,4,1),
      (512,4,2), (118,5,0), (128,5,1), (16,6,0)]
    [(104,0,2), (3088,0,3), (6518,0,4), (2209,0,5), (137,0,6), (1324,1,2),
      (7768,1,3), (5366,1,4), (588,1,5), (124,2,1), (3608,2,2), (5296,2,3),
      (986,2,4), (622,3,1), (2516,3,2), (832,3,3), (489,4,1), (368,4,2),
      (70,5,1)]
    [(100,0,2), (1726,0,3), (3592,0,4), (847,0,5), (8,0,6), (48,1,1),
      (824,1,2), (4314,1,3), (2380,1,4), (63,1,5), (284,2,1), (2116,2,2),
      (2454,2,3), (140,2,4), (84,3,0), (629,3,1), (1216,3,2), (134,3,3),
      (134,4,0), (328,4,1), (64,4,2), (50,5,0), (16,5,1), (2,6,0)]
    [(88,0,2), (2544,0,3), (7670,0,4), (4637,0,5), (534,0,6), (1,0,7),
      (1070,1,2), (7848,1,3), (9316,1,4), (2135,1,5), (25,1,6), (128,2,1),
      (3333,2,2), (8032,2,3), (3388,2,4), (91,2,5), (562,3,1), (3495,3,2),
      (2752,3,3), (140,3,4), (651,4,1), (1191,4,2), (112,4,3), (225,5,1),
      (48,5,2), (9,6,1)]
    []

private theorem checkS4_b : (run 4 S).b = dataS4.b := by
  simp only [run, step, S, dataS4, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem checkS4_w : (run 4 S).w = dataS4.w := by
  simp only [run, step, S, dataS4, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem checkS4_u : (run 4 S).u = dataS4.u := by
  simp only [run, step, S, dataS4, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem checkS4_q : (run 4 S).q = dataS4.q := by
  simp only [run, step, S, dataS4, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem certS4 : run 4 S = dataS4 :=
  Col.equal checkS4_b checkS4_w checkS4_u checkS4_q

end
end Coherent

namespace Coherent
noncomputable section

def dataB5 : Col :=
  tabulate
    [(1680,0,3), (13820,0,4), (16921,0,5), (3423,0,6), (64,0,7), (310,1,2),
      (9590,1,3), (25840,1,4), (11025,1,5), (560,1,6), (2570,2,2), (16900,2,3),
      (14010,2,4), (1472,2,5), (251,3,1), (5690,3,2), (9110,3,3), (1760,3,4),
      (1015,4,1), (3270,4,2), (1120,4,3), (89,5,0), (652,5,1), (400,5,2),
      (65,6,0), (80,6,1), (8,7,0)]
    [(1040,0,3), (8790,0,4), (11275,0,5), (2886,0,6), (138,0,7), (180,1,2),
      (6050,1,3), (16805,1,4), (8125,1,5), (696,1,6), (1540,2,2), (10890,2,3),
      (9725,2,4), (1380,2,5), (115,3,1), (3490,3,2), (6150,3,3), (1420,3,4),
      (460,4,1), (2080,4,2), (830,4,3), (304,5,1), (270,5,2), (39,6,1)]
    [(10,0,2), (660,0,3), (5215,0,4), (5825,0,5), (940,0,6), (8,0,7),
      (190,1,2), (3680,1,3), (9215,1,4), (3184,1,5), (70,1,6), (40,2,1),
      (1150,2,2), (6210,2,3), (4160,2,4), (184,2,5), (280,3,1), (2260,3,2),
      (2760,3,3), (220,3,4), (55,4,0), (530,4,1), (1020,4,2), (140,4,3),
      (80,5,0), (220,5,1), (50,5,2), (26,6,0), (10,6,1), (1,7,0)]
    [(765,0,3), (8170,0,4), (15465,0,5), (6720,0,6), (566,0,7), (1,0,8),
      (135,1,2), (5020,1,3), (19655,1,4), (16000,1,5), (2660,1,6), (26,1,7),
      (1225,2,2), (11230,2,3), (16880,2,4), (5005,2,5), (110,2,6), (105,3,1),
      (3280,3,2), (9690,3,3), (4960,3,4), (200,3,5), (410,4,1), (3060,4,2),
      (2825,4,3), (195,4,4), (430,5,1), (905,5,2), (110,5,3), (130,6,1),
      (35,6,2), (5,7,1)]
    []

private theorem checkB5_b : (run 5 eB).b = dataB5.b := by
  simp only [run, step, eB, dataB5, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem checkB5_w : (run 5 eB).w = dataB5.w := by
  simp only [run, step, eB, dataB5, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem checkB5_u : (run 5 eB).u = dataB5.u := by
  simp only [run, step, eB, dataB5, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem checkB5_q : (run 5 eB).q = dataB5.q := by
  simp only [run, step, eB, dataB5, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem certB5 : run 5 eB = dataB5 :=
  Col.equal checkB5_b checkB5_w checkB5_u checkB5_q

end
end Coherent

namespace Coherent
noncomputable section

def dataW5 : Col :=
  tabulate
    [(2060,0,3), (15360,0,4), (16715,0,5), (2636,0,6), (16,0,7), (410,1,2),
      (11210,1,3), (26925,1,4), (9380,1,5), (270,1,6), (3190,2,2), (18580,2,3),
      (12645,2,4), (864,2,5), (325,3,1), (6580,3,2), (8650,3,3), (1140,3,4),
      (1125,4,1), (3210,4,2), (780,4,3), (55,5,0), (579,5,1), (290,5,2),
      (25,6,0), (50,6,1), (1,7,0)]
    [(1250,0,3), (9650,0,4), (11521,0,5), (2397,0,6), (57,0,7), (215,1,2),
      (6850,1,3), (17580,1,4), (7335,1,5), (385,1,6), (1935,2,2), (11560,2,3),
      (9020,2,4), (877,2,5), (146,3,1), (4015,3,2), (5690,3,3), (955,3,4),
      (725,4,1), (2015,4,2), (560,4,3), (34,5,0), (422,5,1), (190,5,2),
      (40,6,0), (44,6,1), (7,7,0)]
    [(980,0,3), (5975,0,4), (5490,0,5), (670,0,6), (1,0,7), (175,1,2),
      (4790,1,3), (9450,1,4), (2506,1,5), (25,1,6), (1445,2,2), (7030,2,3),
      (3495,2,4), (85,2,5), (35,3,1), (2645,3,2), (2470,3,3), (115,3,4),
      (385,4,1), (935,4,2), (80,4,3), (155,5,1), (30,5,2), (5,6,1)]
    [(875,0,3), (9450,0,4), (16400,0,5), (5866,0,6), (319,0,7), (140,1,2),
      (5755,1,3), (21625,1,4), (15250,1,5), (1841,1,6), (7,1,7), (1340,2,2),
      (12385,2,3), (16840,2,4), (3869,2,5), (45,2,6), (115,3,1), (3600,3,2),
      (9755,3,3), (4035,3,4), (99,3,5), (565,4,1), (3140,4,2), (2310,4,3),
      (105,4,4), (55,5,0), (609,5,1), (760,5,2), (60,5,3), (80,6,0),
      (164,6,1), (20,6,2), (26,7,0), (5,7,1), (1,8,0)]
    [(10,0,2), (40,2,1), (55,4,0), (25,5,0), (1,6,0)]

private theorem checkW5_b : (run 5 eW).b = dataW5.b := by
  simp only [run, step, eW, dataW5, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem checkW5_w : (run 5 eW).w = dataW5.w := by
  simp only [run, step, eW, dataW5, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem checkW5_u : (run 5 eW).u = dataW5.u := by
  simp only [run, step, eW, dataW5, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem checkW5_q : (run 5 eW).q = dataW5.q := by
  simp only [run, step, eW, dataW5, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem certW5 : run 5 eW = dataW5 :=
  Col.equal checkW5_b checkW5_w checkW5_u checkW5_q

end
end Coherent

namespace Coherent
noncomputable section

def dataU5 : Col :=
  tabulate
    [(210,0,3), (5900,0,4), (15050,0,5), (6320,0,6), (330,0,7), (2700,1,3),
      (18110,1,4), (16855,1,5), (2246,1,6), (8,1,7), (360,2,2), (9140,2,3),
      (18780,2,4), (5300,2,5), (70,2,6), (2080,3,2), (10880,3,3), (6000,3,4),
      (184,3,5), (155,4,1), (3430,4,2), (3690,4,3), (220,4,4), (585,5,1),
      (1280,5,2), (140,5,3), (55,6,0), (249,6,1), (50,6,2), (25,7,0),
      (10,7,1), (1,8,0)]
    [(90,0,3), (3550,0,4), (9590,0,5), (4860,0,6), (435,0,7), (1,0,8),
      (1630,1,3), (11110,1,4), (11565,1,5), (2139,1,6), (26,1,7), (161,2,2),
      (5655,2,3), (12145,2,4), (4220,2,5), (110,2,6), (1376,3,2), (6960,3,3),
      (4345,3,4), (200,3,5), (96,4,1), (2235,4,2), (2555,4,3), (195,4,4),
      (330,5,1), (845,5,2), (110,5,3), (126,6,1), (35,6,2), (5,7,1)]
    [(40,0,3), (2630,0,4), (5606,0,5), (1813,0,6), (55,0,7), (1120,1,3),
      (7175,1,4), (5335,1,5), (465,1,6), (3660,2,3), (6355,2,4), (1203,2,5),
      (785,3,2), (3880,3,3), (1425,3,4), (100,4,1), (1315,4,2), (900,4,3),
      (34,5,0), (277,5,1), (320,5,2), (40,6,0), (65,6,1), (7,7,0)]
    [(65,0,3), (2840,0,4), (11670,0,5), (9425,0,6), (1471,0,7), (14,0,8),
      (1075,1,3), (11140,1,4), (18415,1,5), (5989,1,6), (227,1,7), (135,2,2),
      (4715,2,3), (16200,2,4), (10150,2,5), (869,2,6), (1060,3,2), (7885,3,3),
      (9260,3,4), (1505,3,5), (120,4,1), (2234,4,2), (4970,4,3), (1425,4,4),
      (315,5,1), (1559,5,2), (790,5,3), (231,6,1), (250,6,2), (36,7,1)]
    [(55,1,2), (25,2,2), (64,3,1)]

private theorem checkU5_b : (run 5 eU).b = dataU5.b := by
  simp only [run, step, eU, dataU5, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem checkU5_w : (run 5 eU).w = dataU5.w := by
  simp only [run, step, eU, dataU5, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem checkU5_u : (run 5 eU).u = dataU5.u := by
  simp only [run, step, eU, dataU5, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem checkU5_q : (run 5 eU).q = dataU5.q := by
  simp only [run, step, eU, dataU5, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem certU5 : run 5 eU = dataU5 :=
  Col.equal checkU5_b checkU5_w checkU5_u checkU5_q

end
end Coherent

namespace Coherent
noncomputable section

def dataQ5 : Col :=
  tabulate
    [(630,0,3), (4270,0,4), (4170,0,5), (540,0,6), (1,0,7), (135,1,2),
      (3270,1,3), (7025,1,4), (2010,1,5), (25,1,6), (985,2,2), (5090,2,3),
      (2795,2,4), (85,2,5), (105,3,1), (1885,3,2), (1970,3,3), (115,3,4),
      (305,4,1), (745,4,2), (80,4,3), (125,5,1), (30,5,2), (5,6,1)]
    [(370,0,3), (2650,0,4), (2975,0,5), (530,0,6), (7,0,7), (45,1,2),
      (1930,1,3), (4615,1,4), (1670,1,5), (45,1,6), (515,2,2), (3060,2,3),
      (2065,2,4), (99,2,5), (10,3,1), (1065,3,2), (1290,3,3), (105,3,4),
      (155,4,1), (465,4,2), (60,4,3), (99,5,1), (20,5,2), (4,6,1)]
    [(350,0,3), (1705,0,4), (1320,0,5), (130,0,6), (40,1,2), (1520,1,3),
      (2425,1,4), (496,1,5), (460,2,2), (1940,2,3), (700,2,4), (760,3,2),
      (500,3,3), (80,4,1), (190,4,2), (30,5,1)]
    [(250,0,3), (2730,0,4), (4376,0,5), (1327,0,6), (49,0,7), (35,1,2),
      (1650,1,3), (5940,1,4), (3655,1,5), (315,1,6), (365,2,2), (3410,2,3),
      (4160,2,4), (693,2,5), (31,3,1), (995,3,2), (2430,3,3), (735,3,4),
      (195,4,1), (805,4,2), (420,4,3), (34,5,0), (198,5,1), (140,5,2),
      (40,6,0), (35,6,1), (7,7,0)]
    [(10,0,2), (40,2,1), (70,3,1), (55,4,0), (25,5,0), (1,6,0)]

private theorem checkQ5_b : (run 5 eQ).b = dataQ5.b := by
  simp only [run, step, eQ, dataQ5, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem checkQ5_w : (run 5 eQ).w = dataQ5.w := by
  simp only [run, step, eQ, dataQ5, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem checkQ5_u : (run 5 eQ).u = dataQ5.u := by
  simp only [run, step, eQ, dataQ5, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem checkQ5_q : (run 5 eQ).q = dataQ5.q := by
  simp only [run, step, eQ, dataQ5, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem certQ5 : run 5 eQ = dataQ5 :=
  Col.equal checkQ5_b checkQ5_w checkQ5_u checkQ5_q

end
end Coherent

namespace Coherent
noncomputable section

def dataZ5 : Col :=
  tabulate
    [(200,0,3), (7370,0,4), (27235,0,5), (19775,0,6), (2576,0,7), (16,0,8),
      (2960,1,3), (27040,1,4), (39430,1,5), (10634,1,6), (278,1,7), (375,2,2),
      (11840,2,3), (35375,2,4), (17865,2,5), (1064,2,6), (2560,3,2), (17490,3,3),
      (16075,3,4), (1820,3,5), (225,4,1), (4854,4,2), (8460,4,3), (1700,4,4),
      (620,5,1), (2559,5,2), (930,5,3), (356,6,1), (290,6,2), (41,7,1)]
    [(120,0,3), (4560,0,4), (17640,0,5), (13996,0,6), (2347,0,7), (56,0,8),
      (1790,1,3), (16950,1,4), (26556,1,5), (8470,1,6), (416,1,7), (195,2,2),
      (7160,2,3), (22685,2,4), (13090,2,5), (1152,2,6), (1380,3,2), (10630,3,3),
      (10925,3,4), (1632,3,5), (50,4,1), (2888,4,2), (5340,4,3), (1320,4,4),
      (330,5,1), (1663,5,2), (640,5,3), (322,6,1), (200,6,2), (40,7,1)]
    [(125,0,3), (3140,0,4), (9819,0,5), (6183,0,6), (640,0,7), (1,0,8),
      (5,1,2), (1480,1,3), (10620,1,4), (13100,1,5), (2796,1,6), (26,1,7),
      (195,2,2), (5220,2,3), (12595,2,4), (4913,2,5), (110,2,6), (1080,3,2),
      (6730,3,3), (4620,3,4), (200,3,5), (1870,4,2), (2535,4,3), (195,4,4),
      (82,5,1), (775,5,2), (110,5,3), (89,6,1), (35,6,2), (5,7,1)]
    [(75,0,3), (3790,0,4), (19405,0,5), (22225,0,6), (6236,0,7), (312,0,8),
      (1280,1,3), (16450,1,4), (36450,1,5), (18996,1,6), (1978,1,7), (7,1,8),
      (120,2,2), (5980,2,3), (27565,2,4), (25975,2,5), (4940,2,6), (52,2,7),
      (960,3,2), (11240,3,3), (19645,3,4), (6504,3,5), (144,3,6), (50,4,1),
      (2540,4,2), (8685,4,3), (4980,4,4), (204,4,5), (385,5,1), (2354,5,2),
      (2300,5,3), (165,5,4), (55,6,0), (484,6,1), (679,6,2), (80,6,3),
      (80,7,0), (155,7,1), (25,7,2), (26,8,0), (6,8,1), (1,9,0)]
    [(31,3,1), (145,4,1), (89,5,0), (65,6,0), (8,7,0)]

private theorem checkZ5_b : (run 5 Z).b = dataZ5.b := by
  simp only [run, step, Z, dataZ5, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem checkZ5_w : (run 5 Z).w = dataZ5.w := by
  simp only [run, step, Z, dataZ5, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem checkZ5_u : (run 5 Z).u = dataZ5.u := by
  simp only [run, step, Z, dataZ5, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem checkZ5_q : (run 5 Z).q = dataZ5.q := by
  simp only [run, step, Z, dataZ5, tabulate, expand, h, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem certZ5 : run 5 Z = dataZ5 :=
  Col.equal checkZ5_b checkZ5_w checkZ5_u checkZ5_q

end
end Coherent

/-!
A cone over Schur-positive polynomials. The fifth power preserves this cone.
This is enough for iterating I+N, once the first five columns are certified.
-/

namespace Coherent
noncomputable section

inductive InCone : Col → Prop where
  | B : InCone eB
  | W : InCone eW
  | U : InCone eU
  | Q : InCone eQ
  | last : InCone Z
  | sum {v w : Col} : InCone v → InCone w → InCone (plus v w)
  | times {r : R} {v : Col} : Good r → InCone v → InCone (scale r v)

theorem expand_good (a : List (ℕ × ℕ × ℕ)) : Good (expand a) := by
  induction a with
  | nil => exact Good.zero
  | cons z zs ih =>
    rcases z with ⟨c, i, j⟩
    exact Good.add (((Good.nat c).mul (Good.h i)).mul (Good.t.pow j)) ih

theorem tabulate_cone (a b c d e : List (ℕ × ℕ × ℕ)) : InCone (tabulate a b c d e) := by
  have eq : tabulate a b c d e =
      plus (plus (plus (plus (scale (expand a) eB) (scale (expand b) eW))
        (scale (expand c) eU)) (scale (expand d) eQ)) (scale (expand e) Z) := by
    apply Col.equal <;> simp only [tabulate, plus, scale, eB, eW, eU, eQ, Z] <;> ring
  rw [eq]
  exact .sum (.sum (.sum (.sum (.times (expand_good a) .B)
    (.times (expand_good b) .W)) (.times (expand_good c) .U))
      (.times (expand_good d) .Q)) (.times (expand_good e) .last)

theorem fifth_preserves {v : Col} (hv : InCone v) : InCone (run 5 v) := by
  induction hv with
  | B => rw [certB5, dataB5]; apply tabulate_cone
  | W => rw [certW5, dataW5]; apply tabulate_cone
  | U => rw [certU5, dataU5]; apply tabulate_cone
  | Q => rw [certQ5, dataQ5]; apply tabulate_cone
  | last => rw [certZ5, dataZ5]; apply tabulate_cone
  | sum _ _ h₁ h₂ => rw [run_plus]; exact .sum h₁ h₂
  | times hr _ h => rw [run_scale]; exact .times hr h

def Safe (v : Col) : Prop := ∀ i : ℕ, i < 5 → InCone (run i v)

theorem start_safe : Safe S := by
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · rw [certS0, dataS0]; apply tabulate_cone
  · rw [certS1, dataS1]; apply tabulate_cone
  · rw [certS2, dataS2]; apply tabulate_cone
  · rw [certS3, dataS3]; apply tabulate_cone
  · rw [certS4, dataS4]; apply tabulate_cone

theorem Safe.times {v : Col} {r : R} (hv : Safe v) (hr : Good r) : Safe (scale r v) := by
  intro i hi
  rw [run_scale]
  exact .times hr (hv i hi)

theorem Safe.advance {v : Col} (hv : Safe v) : Safe (plus v (step v)) := by
  intro i hi
  rw [run_plus, run_step]
  refine .sum (hv i hi) ?_
  by_cases h : i+1 < 5
  · exact hv (i+1) h
  · rw [show i+1 = 5 by omega]
    exact fifth_preserves (v := v) (hv 0 (by decide))

theorem good_output {v : Col} (hv : InCone v) : Good (output v) := by
  have gs : Good (x + y) := Good.h 1
  have g2 : Good 2 := by simpa using Good.nat 2
  have g4 : Good 4 := by simpa using Good.nat 4
  have g8 : Good 8 := by simpa using Good.nat 8
  induction hv with
  | B =>
    rw [show output eB = 4+2*(x+y)+x*y by simp [output, eB]]
    exact .add (.add g4 (g2.mul gs)) Good.t
  | W =>
    rw [show output eW = 8+2*(x+y) by simp [output, eW]]
    exact .add g8 (g2.mul gs)
  | U =>
    rw [show output eU = 4*(x+y)+4*(x*y) by simp [output, eU]]
    exact .add (g4.mul gs) (g4.mul Good.t)
  | Q =>
    rw [show output eQ = 4 by simp [output, eQ]]
    exact g4
  | last =>
    rw [show output Z = (4+2*(x+y))*(x+y+x*y) by simp only [output, Z]; ring]
    exact .mul (.add g4 (g2.mul gs)) (.add gs Good.t)
  | @sum v w _ _ h₁ h₂ =>
    rw [show output (plus v w) = output v + output w by simp only [output, plus]; ring]
    exact .add h₁ h₂
  | @times r v hr _ h =>
    rw [show output (scale r v) = r * output v by simp only [output, scale]; ring]
    exact hr.mul h

end
end Coherent

/-!
Log-concavity for the counts in Poullot, Proposition 5.4.
The geometric enumeration is the input. The index m is d-4.
-/

namespace Coherent
open Polynomial
noncomputable section

structure Counts where
  T : Polynomial ℤ
  Q : Polynomial ℤ
  C : Polynomial ℤ

def row : ℕ → Counts
  | 0 => ⟨X^4 + 2*X^3, X^4, 2*X^4 + 2*X^3⟩
  | m+1 =>
    let r := row m
    ⟨X*r.T + (1+X)*r.Q + (1+X)*r.C,
     (1+X)*r.Q + X*r.C,
     (X+X^2)*r.T + (1+X)*r.C⟩

def total (m : ℕ) := (row m).T + (row m).Q + (row m).C

theorem relation (m : ℕ) : (row m).C = (1+X)*((row m).T - (row m).Q) := by
  cases m with
  | zero => simp only [row]; ring
  | succ m => simp only [row]; ring

def outer : Polynomial ℤ →+* R := Polynomial.mapRingHom (Polynomial.C : ℤ →+* Polynomial ℤ)
def inner : Polynomial ℤ →+* R := Polynomial.C

theorem outer_X : outer X = x := Polynomial.map_X _
theorem inner_X : inner X = y := rfl

structure Encodes (v : Col) (b q : Polynomial ℤ) : Prop where
  bb : outer b * inner b = v.b
  qb : outer q * inner b = v.w + x*v.u
  bq : outer b * inner q = v.w + y*v.u
  qq : outer q * inner q = v.q

theorem first : Encodes (scale ((x*y)^3) S) ((row 0).T - (row 0).Q) (row 0).Q := by
  constructor <;> simp only [row, map_add, map_sub, map_mul, map_pow, map_ofNat,
    outer_X, inner_X, scale, S] <;> ring

theorem Encodes.next {v : Col} {b q : Polynomial ℤ} (hv : Encodes v b q) :
    Encodes (plus v (step v)) ((1+2*X)*b + X*q) ((X+X^2)*b + (1+X)*q) := by
  constructor <;> simp only [map_add, map_mul, map_one, map_ofNat, map_pow,
    outer_X, inner_X, plus, step]
  · linear_combination (1+2*x)*(1+2*y)*hv.bb + x*(1+2*y)*hv.qb +
      (1+2*x)*y*hv.bq + x*y*hv.qq
  · linear_combination (x+x^2)*(1+2*y)*hv.bb + (1+x)*(1+2*y)*hv.qb +
      (x+x^2)*y*hv.bq + (1+x)*y*hv.qq
  · linear_combination (1+2*x)*(y+y^2)*hv.bb + x*(y+y^2)*hv.qb +
      (1+2*x)*(1+y)*hv.bq + x*(1+y)*hv.qq
  · linear_combination (x+x^2)*(y+y^2)*hv.bb + (1+x)*(y+y^2)*hv.qb +
      (x+x^2)*(1+y)*hv.bq + (1+x)*(1+y)*hv.qq

def lift : ℕ → Col
  | 0 => S
  | m+1 => plus (lift m) (step (lift m))

theorem lift_safe (m : ℕ) : Safe (lift m) := by
  induction m with
  | zero => exact start_safe
  | succ m ih => exact ih.advance

theorem encoded (m : ℕ) :
    Encodes (scale ((x*y)^3) (lift m)) ((row m).T - (row m).Q) (row m).Q := by
  induction m with
  | zero => exact first
  | succ m ih =>
    have heq : scale ((x*y)^3) (lift (m+1)) =
        plus (scale ((x*y)^3) (lift m)) (step (scale ((x*y)^3) (lift m))) := by
      have hs : step (scale ((x*y)^3) (lift m)) = scale ((x*y)^3) (step (lift m)) :=
        run_scale 1 _ _
      rw [hs, lift]
      apply Col.equal <;> simp only [scale, plus] <;> ring
    have eqb : (row (m+1)).T - (row (m+1)).Q =
        (1+2*X)*((row m).T - (row m).Q) + X*(row m).Q := by
      simp only [row, relation m]
      ring
    have eqq : (row (m+1)).Q =
        (X+X^2)*((row m).T - (row m).Q) + (1+X)*(row m).Q := by
      simp only [row, relation m]
      ring
    rw [heq, eqb, eqq]
    exact ih.next

theorem Encodes.read {v : Col} {b q : Polynomial ℤ} (hv : Encodes v b q) :
    outer ((2+X)*b + 2*q) * inner ((2+X)*b + 2*q) = output v := by
  simp only [map_add, map_mul, map_ofNat, outer_X, inner_X, output]
  linear_combination (2+x)*(2+y)*hv.bb + 2*(2+y)*hv.qb + 2*(2+x)*hv.bq + 4*hv.qq

theorem total_output (m : ℕ) :
    outer (total m) * inner (total m) = output (scale ((x*y)^3) (lift m)) := by
  have eq : total m = (2+X)*((row m).T - (row m).Q) + 2*(row m).Q := by
    rw [total, relation]
    ring
  rw [eq, (encoded m).read]

theorem total_good (m : ℕ) : Good (outer (total m) * inner (total m)) := by
  rw [total_output]
  exact good_output (v := scale ((x*y)^3) (lift m))
    (((lift_safe m).times (Good.t.pow 3)) 0 (by decide))

/-- Conjecture 6.2 for the coefficient rows of Proposition 5.4, in every dimension. -/
theorem poullot (m k : ℕ) :
    (total m).coeff k * (total m).coeff (k+2) ≤ (total m).coeff (k+1)^2 :=
  coeff_log_concave (total m) (total_good m) k

end
end Coherent

/-!
A coefficientwise witness. Covers v w means v minus w belongs to the cone.
The relevant monomial rotates between the first and fourth coordinates.
-/

namespace Coherent
noncomputable section

def Covers (v w : Col) : Prop := ∃ d : Col, InCone d ∧ v = plus w d

theorem Covers.refl (v : Col) : Covers v v := by
  refine ⟨scale 0 eB, .times Good.zero .B, ?_⟩
  apply Col.equal <;> simp [scale, plus]

theorem Covers.trans {u v w : Col} (h : Covers u v) (h' : Covers v w) : Covers u w := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := h'
  refine ⟨plus b a, .sum hb ha, ?_⟩
  apply Col.equal <;> simp only [plus, add_assoc]

theorem Covers.times {v w : Col} {r : R} (h : Covers v w) (hr : Good r) :
    Covers (scale r v) (scale r w) := by
  obtain ⟨a, ha, rfl⟩ := h
  refine ⟨scale r a, .times hr ha, ?_⟩
  apply Col.equal <;> simp only [plus, scale, mul_add]

theorem Covers.fifth {v w : Col} (h : Covers v w) : Covers (run 5 v) (run 5 w) := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨run 5 a, fifth_preserves ha, run_plus 5 w a⟩

theorem Covers.read {v w : Col} {r : R} (h : Covers v w) (hr : Good (output w - r)) :
    Good (output v - r) := by
  obtain ⟨a, ha, rfl⟩ := h
  rw [show output (plus w a) - r = output w - r + output a by simp only [output, plus]; ring]
  exact .add hr (good_output ha)

theorem erase_witness {a : List (ℕ × ℕ × ℕ)} {k : ℕ} (hmem : (1, 0, k) ∈ a) :
    ∃ p : R, Good p ∧ expand a = (x*y)^k + p := by
  induction a with
  | nil => simp at hmem
  | cons z zs ih =>
    rw [List.mem_cons] at hmem
    rcases hmem with rfl | hz
    · exact ⟨expand zs, expand_good zs, by simp [expand,h]⟩
    · rcases z with ⟨c,i,j⟩
      obtain ⟨p,hp,he⟩ := ih hz
      refine ⟨(c:R)*h i*(x*y)^j + p,
        .add (((Good.nat c).mul (Good.h i)).mul (Good.t.pow j)) hp, ?_⟩
      rw [expand, he]
      ring

theorem raw_cone {a b c d e : R} (ha : Good a) (hb : Good b) (hc : Good c)
    (hd : Good d) (he : Good e) :
    InCone ⟨a, b+(x+y+x*y)*e, c-e, d⟩ := by
  have eq : (⟨a, b+(x+y+x*y)*e, c-e, d⟩ : Col) =
      plus (plus (plus (plus (scale a eB) (scale b eW))
        (scale c eU)) (scale d eQ)) (scale e Z) := by
    apply Col.equal <;> simp only [plus, scale, eB, eW, eU, eQ, Z] <;> ring
  rw [eq]
  exact .sum (.sum (.sum (.sum (.times ha .B) (.times hb .W))
    (.times hc .U)) (.times hd .Q)) (.times he .last)

theorem table_B {a b c d e : List (ℕ × ℕ × ℕ)} {k : ℕ} (hk : (1, 0, k) ∈ a) :
    Covers (tabulate a b c d e) (scale ((x*y)^k) eB) := by
  obtain ⟨p,hp,he⟩ := erase_witness hk
  refine ⟨_, raw_cone hp (expand_good b) (expand_good c) (expand_good d) (expand_good e), ?_⟩
  apply Col.equal <;> simp [tabulate, scale, eB, plus, he]

theorem table_Q {a b c d e : List (ℕ × ℕ × ℕ)} {k : ℕ} (hk : (1, 0, k) ∈ d) :
    Covers (tabulate a b c d e) (scale ((x*y)^k) eQ) := by
  obtain ⟨p,hp,he⟩ := erase_witness hk
  refine ⟨_, raw_cone (expand_good a) (expand_good b) (expand_good c) hp (expand_good e), ?_⟩
  apply Col.equal <;> simp [tabulate, scale, eQ, plus, he]

theorem B_to_Q : Covers (run 5 eB) (scale ((x*y)^8) eQ) := by
  rw [certB5, dataB5]
  apply table_Q
  decide

theorem Q_to_B : Covers (run 5 eQ) (scale ((x*y)^7) eB) := by
  rw [certQ5, dataQ5]
  apply table_B
  decide

def mark (i : ℕ) : Col :=
  scale ((x*y)^((3 * i + 2) / 2)) (if i % 2 = 0 then eQ else eB)

theorem scale_pow (a b : ℕ) (v : Col) :
    scale ((x*y)^a) (scale ((x*y)^b) v) = scale ((x*y)^(a+b)) v := by
  apply Col.equal <;> simp only [scale, pow_add, mul_assoc]

theorem rotate (i : ℕ) : Covers (run 5 (mark i)) (mark (i+5)) := by
  unfold mark
  rw [run_scale]
  by_cases hi : i % 2 = 0
  · rw [if_pos hi, if_neg (show (i+5)%2 ≠ 0 by omega)]
    have h := Q_to_B.times (Good.t.pow ((3 * i + 2) / 2))
    rw [scale_pow, show (3 * i + 2) / 2 + 7 = (3*(i+5)+2)/2 by omega] at h
    exact h
  · rw [if_neg hi, if_pos (show (i+5)%2 = 0 by omega)]
    have h := B_to_Q.times (Good.t.pow ((3 * i + 2) / 2))
    rw [scale_pow, show (3 * i + 2) / 2 + 8 = (3*(i+5)+2)/2 by omega] at h
    exact h

theorem marked (i : ℕ) : Covers (run i S) (mark i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < 5
    · have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · rw [certS0, dataS0]
        exact table_Q (k := 1) (by decide)
      · rw [certS1, dataS1]
        exact table_B (k := 2) (by decide)
      · rw [certS2, dataS2]
        exact table_Q (k := 4) (by decide)
      · rw [certS3, dataS3]
        exact table_B (k := 5) (by decide)
      · rw [certS4, dataS4]
        exact table_Q (k := 7) (by decide)
    · obtain ⟨j, rfl⟩ : ∃ j, i = j+5 := ⟨i-5, by omega⟩
      exact (ih j (by omega)).fifth.trans (rotate j)

end
end Coherent

/-!
Strict log-concavity. In each dimension use the first power of N that
can contribute to the requested degree. No degree formula is assumed.
-/

namespace Coherent
noncomputable section

theorem Safe.next {v : Col} (h : Safe v) : Safe (step v) := by
  intro i hi
  rw [run_step]
  by_cases hi' : i+1 < 5
  · exact h (i+1) hi'
  · rw [show i+1 = 5 by omega]
    exact fifth_preserves (v := v) (h 0 (by decide))

theorem Safe.all {v : Col} (h : Safe v) (i : ℕ) : InCone (run i v) := by
  induction i generalizing v with
  | zero => exact h 0 (by decide)
  | succ i ih => rw [← run_step]; exact ih h.next

/-- All terms of the binomial expansion occur at least once. -/
theorem term (m i j : ℕ) (h : j ≤ m) : Covers (run i (lift m)) (run (i+j) S) := by
  induction m generalizing i j with
  | zero =>
    have hj : j = 0 := by omega
    subst j
    exact Covers.refl _
  | succ m ih =>
    rw [lift, run_plus, run_step]
    cases j with
    | zero =>
      have h₁ : Covers (plus (run i (lift m)) (run (i+1) (lift m))) (run i (lift m)) :=
        ⟨_, (lift_safe m).all (i+1), rfl⟩
      exact h₁.trans (ih i 0 (Nat.zero_le m))
    | succ j =>
      have h₂ : Covers (plus (run i (lift m)) (run (i+1) (lift m))) (run (i+1) (lift m)) := by
        refine ⟨_, (lift_safe m).all i, ?_⟩
        apply Col.equal <;> simp only [plus, add_comm]
      rw [show i+j.succ = i+1+j by omega]
      exact h₂.trans (ih (i+1) j (by omega))

theorem included (m i : ℕ) (hi : i ≤ m) : Covers (lift m) (run i S) := by
  have h := term m 0 i hi
  rw [Nat.zero_add] at h
  exact h

theorem output_scale (r : R) (v : Col) : output (scale r v) = r * output v := by
  simp only [output, scale]
  ring

theorem entry (i k : ℕ)
    (ha : k = (3 * i + 2) / 2 ∨ (i % 2 ≠ 0 ∧ k = (3 * i + 2) / 2 + 1)) :
    Good (output (mark i) - (x*y)^k) := by
  have gs : Good (x+y) := Good.h 1
  have g2 : Good 2 := by simpa using Good.nat 2
  have g3 : Good 3 := by simpa using Good.nat 3
  have g4 : Good 4 := by simpa using Good.nat 4
  unfold mark
  rw [output_scale]
  by_cases he : i % 2 = 0
  · rw [if_pos he, show k = (3 * i + 2) / 2 by omega]
    rw [show ∀ a : R, a * output eQ - a = a * 3 by intro a; simp only [output, eQ]; ring]
    exact (Good.t.pow _).mul g3
  · rw [if_neg he]
    rcases ha with hh | ⟨_,hh⟩
    · rw [hh, show ∀ a : R, a * output eB - a = a * (3+2*(x+y)+x*y) by
        intro a; simp only [output, eB]; ring]
      exact (Good.t.pow _).mul (.add (.add g3 (g2.mul gs)) Good.t)
    · rw [hh, pow_succ, show ∀ a : R, a * output eB - a*(x*y) = a * (4+2*(x+y)) by
        intro a; simp only [output, eB]; ring]
      exact (Good.t.pow _).mul (.add g4 (g2.mul gs))

theorem survivor (m k : ℕ) (h : 2 * k ≤ 3 * m + 3) :
    Good (output (lift m) - (x*y)^k) := by
  by_cases hz : k = 0
  · subst k
    refine (included m 0 (by omega)).read ?_
    rw [show output (run 0 S) - (x*y)^0 = 15 + 16*(x+y) + 16*(x*y) by
      simp only [run, S, output]; ring]
    have g15 : Good 15 := by simpa using Good.nat 15
    have g16 : Good 16 := by simpa using Good.nat 16
    exact .add (.add g15 (g16.mul (Good.h 1))) (g16.mul Good.t)
  · let i := (2*k-1)/3
    have hi : i ≤ m := by unfold i; omega
    refine ((included m i hi).trans (marked i)).read (entry i k ?_)
    unfold i
    omega

/-- In dimension d=m+4 the central length is k+1.
This includes the first and last positive lengths using zero outside the row. -/
theorem poullot_strict (m k : ℕ) (hlo : 3 ≤ k + 1) (hhi : 2 * (k + 1) ≤ 3 * (m + 3)) :
    (total m).coeff k * (total m).coeff (k+2) < (total m).coeff (k+1)^2 := by
  apply coeff_strict
  change Good (outer (total m) * inner (total m) - (x * y) ^ (k + 1))
  rw [total_output, output_scale, show k+1 = 3+(k-2) by omega, pow_add, ← mul_sub]
  exact (Good.t.pow 3).mul (survivor m (k-2) (by omega))

end
end Coherent

end Principia.MathDB.P405093
