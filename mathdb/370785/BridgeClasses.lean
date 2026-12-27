import CD
import BridgeLimits
import Principia.MathDB.Problem370786

/-!
# Rational statements in the existing Principia notation

The archived 7.2 predicate takes S and both symbols before it binds p and q.
Here the modulus in S and the symbols depend on that prime pair. We keep
the archived G and the exact right-hand side in ℚ. For 7.3 and 7.4 we
construct the function needed by the original equivalence theorem.
-/
namespace Principia.MathDB.ChamberlandDilcher
open SquareResidue Finset ArithmeticFunction
noncomputable section

/-- With the arguments bound in the order used by the archived predicate,
even S(1,1) would have to be a single rational number for all prime pairs.
A two-by-two difference rules this out regardless of the choice of H. -/
theorem archived72_fixed_parameters_impossible (S : ℕ → ℕ → ℚ) (H : ℕ → ℚ)
    (lpq lqp : ℤ) : ¬ P370786.Conjecture72 S H lpq lqp := by
  intro h
  have simple (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
      (hp4 : p%4=3) (hq4 : q%4=3) (hpq : p ≠ q) :
      S 1 1 = ((p:ℚ)*q-1)/2-H p-H q := by
    simpa [P370786.G_one, P370786.G_zero] using
      h p q 1 1 hp hq hp4 hq4 hpq (by decide) (by decide)
  have h1 := simple 3 11 (by decide) (by decide) rfl rfl (by decide)
  have h2 := simple 3 19 (by decide) (by decide) rfl rfl (by decide)
  have h3 := simple 7 11 (by decide) (by decide) rfl rfl (by decide)
  have h4 := simple 7 19 (by decide) (by decide) rfl rfl (by decide)
  norm_num at h1 h2 h3 h4
  linarith

def weightedClass (d : ℕ) : ℚ :=
  2 * ((orderClassNumber (-(d:ℤ)) : ℚ) / orderUnitCount (-(d:ℤ)))

theorem weightedClass_cast (d : ℕ) : (weightedClass d : ℝ) = hStar d := by
  unfold weightedClass hStar classRatio
  push_cast
  rfl

def archivedH (d : ℕ) : ℚ := if d%4=3 then weightedClass d else 0

theorem archivedH_cast (d : ℕ) :
    (archivedH d : ℝ) = cdClassTerm d := by
  simp only [archivedH, cdClassTerm, apply_ite (Rat.cast : ℚ → ℝ),
    weightedClass_cast, Rat.cast_zero]

theorem archived73 : ∀ n ∈ P370788.OddSF,
    P370788.f n = (1 - (n : ℚ)) / 4 * P370788.delta n -
      (1 / 2) * ∑ d ∈ n.divisors, archivedH d := by
  intro n hn
  apply (P370788.floor_iff_divisor_sum archivedH n).mpr
  apply Rat.cast_injective (α := ℝ)
  have h := conjecture73_divisor_form n hn.2 hn.1
  simp only [Rat.cast_sum, archivedH_cast, P370788.g, Rat.cast_sub,
    Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat,
    archived_defect]
  rw [h, cdSignal]
  unfold P370788.delta
  split_ifs <;> norm_num [quarterError, Problem357173.quarterDefect]

theorem archived74 : ∀ n ∈ P370788.OddSF,
    ∑ x ∈ n.divisorsAntidiagonal, moebius x.1 • P370788.g x.2 = archivedH n :=
  P370788.main_spine archivedH archived73

theorem archivedG_cast (p t : ℕ) :
    ((P370786.G t p : ℤ) : ℝ) = geomU p t := by
  unfold P370786.G geomU
  push_cast
  rfl

open P370786 in
theorem archived72 (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp4 : p%4=3) (hq4 : q%4=3) (hpq : p ≠ q) (ha : 0 < a) (hb : 0 < b) :
    (residueSum (p^a*q^b) : ℚ) / (p^a*q^b) =
      ((p ^ a * q ^ b : ℚ) - (p ^ (a / 2) * q ^ (b / 2) : ℚ)) / 2
        - ((G ((a + 1) / 2) p * (G (b / 2 + 1) q +
          jacobiSym (p:ℤ) q * G (b / 2) q) : ℤ) : ℚ) * weightedClass p
        - ((G ((b + 1) / 2) q * (G (a / 2 + 1) p +
          jacobiSym (q:ℤ) p * G (a / 2) p) : ℤ) : ℚ) * weightedClass q := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  apply Rat.cast_injective (α := ℝ)
  have h := conjecture72_full p q a b hp hq hpq hp4 hq4
  simp only [Nat.succ_eq_add_one, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_natCast, Rat.cast_sub, Rat.cast_add, Rat.cast_ofNat, Rat.cast_intCast,
    Int.cast_mul, Int.cast_add, archivedG_cast, weightedClass_cast]
  rw [show (a+1+1)/2 = a/2+1 by omega, show (b+1+1)/2 = b/2+1 by omega]
  push_cast at h
  rw [h]
  ring

end
end Principia.MathDB.ChamberlandDilcher
