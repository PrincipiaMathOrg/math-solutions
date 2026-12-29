import Rows

/-!
# Exact cyclotomic examples
Every coefficient, factor order, and shape inequality is checked in Lean.
-/

namespace CycloData
open Polynomial

def weakIds : List ℕ := [4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 9, 9, 9, 9,
    9, 9, 9, 16, 16, 30, 30, 30]

def weakCoeffs : List ℤ :=
  [1, 3, 9, 23, 49, 96, 181, 311, 515, 822,
   1252, 1837, 2638, 3648, 4919, 6499, 8382, 10551, 13117, 15971,
   19130, 22653, 26514, 30566, 35066, 39834, 44873, 50277, 56154, 62151,
   68703, 75570, 82741, 90169, 98140, 106023, 114346, 122698, 131184, 139503,
   148086, 156110, 164275, 171873, 179219, 185890, 192401, 197739, 202981, 207204,
   210851, 213612, 216203, 217403, 218582, 218856, 218582, 217403, 216203, 213612,
   210851, 207204, 202981, 197739, 192401, 185890, 179219, 171873, 164275, 156110,
   148086, 139503, 131184, 122698, 114346, 106023, 98140, 90169, 82741, 75570,
   68703, 62151, 56154, 50277, 44873, 39834, 35066, 30566, 26514, 22653,
   19130, 15971, 13117, 10551, 8382, 6499, 4919, 3648, 2638, 1837,
   1252, 822, 515, 311, 181, 96, 49, 23, 9, 3,
   1]

theorem weak_product :
    reprPoly weakCoeffs = cg weakIds := by
  have h : multiplyAll (weakIds.map row) = weakCoeffs := by decide +kernel
  rw [← h]
  exact repr_cg domain row valid weakIds (by decide +kernel)

theorem weak_shape : Example weakIds 110 true false :=
  certify weakIds weakCoeffs 110 true false weak_product
    (by decide +kernel) (by decide +kernel)

def strictIds : List ℕ := [4, 4, 4, 4, 4, 8, 8, 8, 8, 9, 9, 9, 9, 9,
    9, 9, 16, 16, 16, 30, 30, 30]

def strictCoeffs : List ℤ :=
  [1, 3, 8, 20, 41, 76, 140, 235, 376, 590,
   885, 1270, 1802, 2474, 3298, 4336, 5599, 7037, 8770, 10771,
   12998, 15530, 18435, 21535, 25013, 28850, 32977, 37398, 42307, 47406,
   52910, 58730, 64897, 71273, 78116, 85027, 92384, 99822, 107503, 115251,
   123324, 131028, 139091, 146868, 154474, 161720, 169111, 175522, 181956, 187792,
   193170, 197693, 202252, 205600, 208731, 210995, 212832, 213612, 214222, 213612,
   212832, 210995, 208731, 205600, 202252, 197693, 193170, 187792, 181956, 175522,
   169111, 161720, 154474, 146868, 139091, 131028, 123324, 115251, 107503, 99822,
   92384, 85027, 78116, 71273, 64897, 58730, 52910, 47406, 42307, 37398,
   32977, 28850, 25013, 21535, 18435, 15530, 12998, 10771, 8770, 7037,
   5599, 4336, 3298, 2474, 1802, 1270, 885, 590, 376, 235,
   140, 76, 41, 20, 8, 3, 1]

theorem strict_product :
    reprPoly strictCoeffs = cg strictIds := by
  have h : multiplyAll (strictIds.map row) = strictCoeffs := by decide +kernel
  rw [← h]
  exact repr_cg domain row valid strictIds (by decide +kernel)

theorem strict_shape : Example strictIds 116 true true :=
  certify strictIds strictCoeffs 116 true true strict_product
    (by decide +kernel) (by decide +kernel)

end CycloData
