import UpperCodes
import Mathlib.Algebra.Polynomial.RuleOfSigns

/-!
The endpoints of the five-place enclosure for alpha give the same
signs for all 1831 coefficients. The six cuts below specify the complete
sign sequence in increasing order of degree.
-/
namespace WakhareSix

def plusAt (i : ℕ) : Bool :=
  decide (i < 407 ∨ 446 ≤ i ∧ i < 556 ∨ 701 ≤ i ∧ i < 893 ∨ 1379 ≤ i)

def passes (i fp fm gp gm : ℕ) : Bool :=
  if plusAt i then
    decide (31 * 97753 * fm + 30 * 100000 * gp < 31 * 97752 * fp + 30 * 100000 * gm)
  else
    decide (31 * 97753 * fp + 30 * 100000 * gm < 31 * 97752 * fm + 30 * 100000 * gp)

def checkAll (fp fm gp gm : ℕ) : Bool :=
  (List.range 1831).all (fun i => passes i (block 2048 fp i) (block 2048 fm i)
    (block 2048 gp i) (block 2048 gm i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem check_all : checkAll (encoded 31 true) (encoded 31 false)
    (encoded 30 true) (encoded 30 false) = true := by
  decide +kernel

theorem passes_coeff (i : ℕ) (hi : i < 1831) :
    passes i ((form 31 true).coeff i) ((form 31 false).coeff i)
      ((form 30 true).coeff i) ((form 30 false).coeff i) = true := by
  have hc := check_all
  rw [checkAll, List.all_eq_true] at hc
  specialize hc i (List.mem_range.mpr hi)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := fits_all
  rw [block_form h₁, block_form h₂, block_form h₃, block_form h₄] at hc
  exact hc

def wantedSign (i : ℕ) : SignType := if plusAt i then 1 else -1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem changes :
    ((((List.range 1831).reverse.map wantedSign).filter (· ≠ 0)).destutter
      (· ≠ ·)).length - 1 = 6 := by
  decide +kernel

end WakhareSix
