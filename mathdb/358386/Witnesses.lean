import Atoms
import Small
import Large

/-!
# Explicit atoms and sharp examples

These theorems certify the examples themselves. Search minimality is
addressed separately by exhaustive enumeration.
-/

namespace CycloData
open Polynomial

theorem minA_atom : excludesSplit start (cg minAIds) := by
  apply linear_obstruction
  rw [← minA_product, repr_coeff]
  decide +kernel

theorem minB_atom : excludesSplit start (cg minBIds) := by
  apply linear_obstruction
  rw [← minB_product, repr_coeff]
  decide +kernel

theorem minC_atom : excludesSplit start (cg minCIds) := by
  apply linear_obstruction
  rw [← minC_product, repr_coeff]
  decide +kernel

theorem source66_atom : excludesSplit start (cg source66Ids) := by
  apply linear_obstruction
  rw [← source66_product, repr_coeff]
  decide +kernel

theorem weak_atom : excludesSplit curvedStart (cg weakIds) := by
  apply saturation_obstruction
  rw [← weak_product, repr_coeff, repr_coeff]
  decide +kernel

theorem strict_atom : excludesSplit curvedStart (cg strictIds) := by
  apply saturation_obstruction
  rw [← strict_product, repr_coeff, repr_coeff]
  decide +kernel

theorem weak_not_strict : ¬ logConcave (cg weakIds) 110 true := by
  intro h
  have ht := h 0 (by decide)
  rw [← weak_product, repr_coeff, repr_coeff, repr_coeff] at ht
  exact (by decide +kernel : ¬ curvature true
    (atIndex weakCoeffs 0) (atIndex weakCoeffs 1) (atIndex weakCoeffs 2)) ht

theorem strictly_concave_example :
    ∃ ns : List ℕ, Example ns 116 true true ∧ excludesSplit curvedStart (cg ns) :=
  ⟨strictIds, strict_shape, strict_atom⟩

theorem three_unimodal_examples :
    Example minAIds 60 false false ∧ Example minBIds 60 false false ∧
    Example minCIds 60 false false ∧
    cg minAIds ≠ cg minBIds ∧ cg minAIds ≠ cg minCIds ∧ cg minBIds ≠ cg minCIds := by
  refine ⟨minA_shape, minB_shape, minC_shape, ?_, ?_, ?_⟩
  · intro h
    have hx := congrArg (fun f : ℤ[X] => f.coeff 2) h
    rw [← minA_product, ← minB_product, repr_coeff, repr_coeff] at hx
    exact (by decide +kernel : atIndex minACoeffs 2 ≠ atIndex minBCoeffs 2) hx
  · intro h
    have hx := congrArg (fun f : ℤ[X] => f.coeff 2) h
    rw [← minA_product, ← minC_product, repr_coeff, repr_coeff] at hx
    exact (by decide +kernel : atIndex minACoeffs 2 ≠ atIndex minCCoeffs 2) hx
  · intro h
    have hx := congrArg (fun f : ℤ[X] => f.coeff 30) h
    rw [← minB_product, ← minC_product, repr_coeff, repr_coeff] at hx
    exact (by decide +kernel : atIndex minBCoeffs 30 ≠ atIndex minCCoeffs 30) hx

end CycloData
