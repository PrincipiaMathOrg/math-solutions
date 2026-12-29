import Shape

/-!
# A table checked by the cyclotomic divisor identity

Only indices in the divisor closure of the six products occur here.
The default empty list is never used for a certified index.
-/

namespace CycloData

def domain : List ℕ := [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 25, 30]

def row : ℕ → List ℤ
  | 1 => [-1, 1]
  | 2 => [1, 1]
  | 3 => [1, 1, 1]
  | 4 => [1, 0, 1]
  | 5 => [1, 1, 1, 1, 1]
  | 6 => [1, -1, 1]
  | 8 => [1, 0, 0, 0, 1]
  | 9 => [1, 0, 0, 1, 0, 0, 1]
  | 10 => [1, -1, 1, -1, 1]
  | 12 => [1, 0, -1, 0, 1]
  | 15 => [1, -1, 0, 1, -1, 1, 0, -1, 1]
  | 16 => [1, 0, 0, 0, 0, 0, 0, 0, 1]
  | 25 => [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]
  | 30 => [1, 1, 0, -1, -1, -1, 0, 1, 1]
  | _ => []

theorem valid : tableOK domain row = true := by decide +kernel

theorem row_eq (n : ℕ) (hn : n ∈ domain) :
    reprPoly (row n) = Polynomial.cyclotomic n ℤ :=
  table_sound domain row valid n hn

end CycloData
