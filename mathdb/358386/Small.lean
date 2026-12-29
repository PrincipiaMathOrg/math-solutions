import Rows

/-!
# Exact cyclotomic examples
Every coefficient, factor order, and shape inequality is checked in Lean.
-/

namespace CycloData
open Polynomial

def minAIds : List ℕ := [4, 4, 4, 4, 4, 8, 9, 9, 9, 25, 30]

def minACoeffs : List ℤ :=
  [1, 1, 5, 7, 13, 21, 29, 41, 57, 68,
   89, 101, 118, 130, 144, 153, 162, 170, 177, 180,
   197, 198, 217, 229, 241, 260, 273, 285, 299, 300,
   308, 300, 299, 285, 273, 260, 241, 229, 217, 198,
   197, 180, 177, 170, 162, 153, 144, 130, 118, 101,
   89, 68, 57, 41, 29, 21, 13, 7, 5, 1,
   1]

theorem minA_product :
    reprPoly minACoeffs = cg minAIds := by
  have h : multiplyAll (minAIds.map row) = minACoeffs := by decide +kernel
  rw [← h]
  exact repr_cg domain row valid minAIds (by decide +kernel)

theorem minA_shape : Example minAIds 60 false false :=
  certify minAIds minACoeffs 60 false false minA_product
    (by decide +kernel) (by decide +kernel)

def minBIds : List ℕ := [4, 4, 4, 4, 8, 8, 9, 9, 12, 25, 30]

def minBCoeffs : List ℤ :=
  [1, 1, 3, 4, 6, 8, 13, 15, 21, 24,
   29, 31, 40, 41, 47, 49, 53, 53, 62, 62,
   67, 68, 74, 75, 84, 86, 90, 91, 96, 96,
   100, 96, 96, 91, 90, 86, 84, 75, 74, 68,
   67, 62, 62, 53, 53, 49, 47, 41, 40, 31,
   29, 24, 21, 15, 13, 8, 6, 4, 3, 1,
   1]

theorem minB_product :
    reprPoly minBCoeffs = cg minBIds := by
  have h : multiplyAll (minBIds.map row) = minBCoeffs := by decide +kernel
  rw [← h]
  exact repr_cg domain row valid minBIds (by decide +kernel)

theorem minB_shape : Example minBIds 60 false false :=
  certify minBIds minBCoeffs 60 false false minB_product
    (by decide +kernel) (by decide +kernel)

def minCIds : List ℕ := [4, 4, 4, 8, 8, 9, 9, 9, 25, 30]

def minCCoeffs : List ℤ :=
  [1, 1, 3, 5, 7, 11, 17, 21, 29, 36,
   43, 49, 60, 64, 70, 77, 80, 82, 91, 92,
   97, 102, 109, 113, 123, 130, 135, 141, 147, 148,
   152, 148, 147, 141, 135, 130, 123, 113, 109, 102,
   97, 92, 91, 82, 80, 77, 70, 64, 60, 49,
   43, 36, 29, 21, 17, 11, 7, 5, 3, 1,
   1]

theorem minC_product :
    reprPoly minCCoeffs = cg minCIds := by
  have h : multiplyAll (minCIds.map row) = minCCoeffs := by decide +kernel
  rw [← h]
  exact repr_cg domain row valid minCIds (by decide +kernel)

theorem minC_shape : Example minCIds 60 false false :=
  certify minCIds minCCoeffs 60 false false minC_product
    (by decide +kernel) (by decide +kernel)

def source66Ids : List ℕ := [4, 4, 4, 4, 4, 4, 4, 9, 9, 9, 9, 25, 30]

def source66Coeffs : List ℤ :=
  [1, 1, 7, 10, 24, 42, 63, 105, 147, 198,
   283, 337, 437, 524, 592, 701, 763, 829, 920, 940,
   1025, 1058, 1109, 1184, 1220, 1319, 1381, 1450, 1570, 1588,
   1704, 1737, 1746, 1810, 1746, 1737, 1704, 1588, 1570, 1450,
   1381, 1319, 1220, 1184, 1109, 1058, 1025, 940, 920, 829,
   763, 701, 592, 524, 437, 337, 283, 198, 147, 105,
   63, 42, 24, 10, 7, 1, 1]

theorem source66_product :
    reprPoly source66Coeffs = cg source66Ids := by
  have h : multiplyAll (source66Ids.map row) = source66Coeffs := by decide +kernel
  rw [← h]
  exact repr_cg domain row valid source66Ids (by decide +kernel)

theorem source66_shape : Example source66Ids 66 false false :=
  certify source66Ids source66Coeffs 66 false false source66_product
    (by decide +kernel) (by decide +kernel)

end CycloData
