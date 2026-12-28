import Maximal
import Mathlib.Data.Nat.Sqrt

/-!
# The quadratic staircase and maximal runs in either parity

We use natural square roots. The equivalence with the square inequality
retains equality at a square upper endpoint and excludes it at the lower
one. All levels are indexed before passage to any one parity.
-/

namespace Blocks
namespace Square

def ceiling (n k : ℕ) : ℕ := (k * k + (n - 1)) / n

def root (n j : ℕ) : ℕ := Nat.sqrt (j * n)

def difference (n j : ℕ) : ℕ := root n j - root n (j - 1)

variable {n : ℕ}

theorem ceiling_le (hn : 0 < n) (j k : ℕ) :
    ceiling n k ≤ j ↔ k * k ≤ j * n := by
  unfold ceiling
  rw [Nat.div_le_iff_le_mul hn]
  omega

theorem ceiling_le_iff (hn : 0 < n) (j k : ℕ) :
    ceiling n k ≤ j ↔ k ≤ root n j := by
  rw [ceiling_le hn, root, Nat.le_sqrt]

theorem root_mono (n : ℕ) {i j : ℕ} (h : i ≤ j) :
    root n i ≤ root n j :=
  Nat.sqrt_le_sqrt (Nat.mul_le_mul_right n h)

theorem ceiling_mono (n : ℕ) {i j : ℕ} (h : i ≤ j) :
    ceiling n i ≤ ceiling n j :=
  Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_self_le_mul_self h) _)

theorem ceiling_zero (hn : 0 < n) : ceiling n 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [ceiling_le hn]
  simp

theorem ceiling_pos (hn : 0 < n) : 0 < ceiling n 1 := by
  have h : ¬ ceiling n 1 ≤ 0 := by rw [ceiling_le hn]; simp
  omega

theorem ceiling_end (hn : 0 < n) : ceiling n n = n := by
  refine Nat.le_antisymm ((ceiling_le hn n n).2 le_rfl) ?_
  have h := (ceiling_le hn (ceiling n n) n).1 le_rfl
  exact Nat.le_of_mul_le_mul_right h hn

private theorem reflection_aux (k n : ℕ) (hk : k ≤ n) :
    (n - k) * (n - k) + 2 * k * n = n * n + k * k := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [Nat.add_sub_cancel_left, Nat.two_mul, Nat.add_mul, Nat.mul_add, Nat.mul_comm s k]
  omega

theorem ceiling_reflection (hn : 0 < n) (k : ℕ) (hk : k ≤ n) :
    ceiling n (n - k) + 2 * k = n + ceiling n k := by
  unfold ceiling
  rw [Nat.add_comm n (_ / n), ← Nat.add_mul_div_right _ _ hn,
    ← Nat.add_mul_div_right _ _ hn]
  have h := reflection_aux k n hk
  congr 1
  omega

def staircase (hn : 0 < n) : Staircase n where
  c := ceiling n
  positive := hn
  mono := fun _ _ h => ceiling_mono n h
  at_zero := ceiling_zero hn
  at_end := ceiling_end hn
  at_one := ceiling_pos hn
  reflection := ceiling_reflection hn

theorem bucket (hn : 0 < n) {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    ceiling n k = j ↔ root n (j - 1) < k ∧ k ≤ root n j := by
  have a := ceiling_le_iff hn (j - 1) k
  have b := ceiling_le_iff hn j k
  omega

theorem flat_iff (hn : 0 < n) {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n)
    (k : ℕ) :
    Flat (staircase hn) j k ↔
      root n (j - 1) + 2 ≤ k ∧ k ≤ root n j := by
  have hl := bucket hn hj (k - 1)
  have hr := bucket hn hj k
  have hb := root_mono n hjn
  have he : root n n = n := Nat.sqrt_eq n
  change (1 ≤ j ∧ j ≤ n ∧ 1 ≤ k ∧ k ≤ n ∧
    ceiling n (k - 1) = j ∧ ceiling n k = j) ↔ _
  omega

theorem missing_iff (hn : 0 < n) {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    Missing (staircase hn) j ↔ difference n j = 0 := by
  have hb := root_mono n hjn
  have he : root n n = n := Nat.sqrt_eq n
  have hm := root_mono n (Nat.sub_le j 1)
  unfold difference
  constructor
  · rintro ⟨_, _, h⟩
    have hx : ceiling n (root n j) ≠ j := h _ (by omega)
    rw [ne_eq, bucket hn hj] at hx
    omega
  · intro h
    have hne : ∀ k, ceiling n k ≠ j := by
      intro k
      rw [ne_eq, bucket hn hj]
      omega
    have hlt : j < n := by
      have hk := hne n
      rw [ceiling_end hn] at hk
      omega
    exact ⟨hj, hlt, fun k _ => hne k⟩

theorem one_step (hn : 0 < n) (i : ℕ) (hi : 2 * i + 1 ≤ n) :
    ceiling n (i + 1) ≤ ceiling n i + 1 := by
  have h := (ceiling_le hn (ceiling n i) i).1 le_rfl
  rw [ceiling_le hn]
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

theorem strict_step (hn : 0 < n) (j : ℕ) (hj : n ≤ 2 * j + 1) :
    ceiling n j < ceiling n (j + 1) := by
  have h := (ceiling_le hn (ceiling n (j + 1)) (j + 1)).1 le_rfl
  have hp : 0 < ceiling n (j + 1) :=
    Nat.lt_of_lt_of_le (ceiling_pos hn) (ceiling_mono n (by omega))
  have he : ceiling n (j + 1) * n = (ceiling n (j + 1) - 1) * n + n := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
  have hu : ceiling n j ≤ ceiling n (j + 1) - 1 := by
    rw [ceiling_le hn]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at h
    omega
  omega

theorem separated_steps (hn : 0 < n) (i j : ℕ) (hij : i < j)
    (h : ceiling n (i + 1) = ceiling n i + 2) :
    ceiling n j < ceiling n (j + 1) := by
  apply strict_step hn
  by_cases hi : 2 * i + 1 ≤ n
  · have := one_step hn i hi
    omega
  · omega

theorem separated (hn : 0 < n) : Separated (staircase hn) :=
  fun i j hij _ h => separated_steps hn i j hij h

def first (n j : ℕ) := imageLevel (n := n) j (root n j)

def last (n j : ℕ) := imageLevel (n := n) j (root n (j - 1) + 2)

def InRun (n j y : ℕ) : Prop :=
  1 ≤ j ∧ j ≤ n ∧ 2 ≤ difference n j ∧
    first n j ≤ y ∧ y ≤ last n j ∧ y % 2 = (n + j + 1) % 2

theorem endpoints (hn : 0 < n) {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n)
    (hd : 2 ≤ difference n j) :
    Flat (staircase hn) j (root n (j - 1) + 2) ∧
    Flat (staircase hn) j (root n j) ∧
    (∀ k, Flat (staircase hn) j k →
      root n (j - 1) + 2 ≤ k ∧ k ≤ root n j) := by
  unfold difference at hd
  exact ⟨(flat_iff hn hj hjn _).2 (by omega), (flat_iff hn hj hjn _).2 (by omega),
    fun k => (flat_iff hn hj hjn k).1⟩

theorem inRun_iff (hn : 0 < n) (j y : ℕ) :
    InRun n j y ↔ Block (staircase hn) j y := by
  constructor
  · rintro ⟨hj, hjn, hd, h⟩
    obtain ⟨lo, hi, b⟩ := endpoints hn hj hjn hd
    exact (block_exact_interval _ _ _ _ lo hi b y).2 h
  · intro h
    have hw := h
    obtain ⟨k, hk, _⟩ := hw
    have hj := hk.1
    have hjn := hk.2.1
    have hk' := (flat_iff hn hj hjn k).1 hk
    have hd : 2 ≤ difference n j := by unfold difference; omega
    obtain ⟨lo, hi, b⟩ := endpoints hn hj hjn hd
    exact ⟨hj, hjn, hd, (block_exact_interval _ _ _ _ lo hi b y).1 h⟩

theorem run_bounds (hn : 0 < n) {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n)
    (hd : 2 ≤ difference n j) :
    1 ≤ first n j ∧ last n j < n ∧
    last n j = first n j + 2 * (difference n j - 2) ∧
    first n j % 2 = (n + j + 1) % 2 := by
  obtain ⟨lo, hi, _⟩ := endpoints hn hj hjn hd
  have hl : 1 ≤ first n j := (flat_missing _ _ _ hi).1
  have hu : last n j < n := (flat_missing _ _ _ lo).2.1
  refine ⟨hl, hu, ?_, image_parity _ _ _ hi⟩
  unfold first last imageLevel difference at *
  omega

theorem run_maximal (hn : 0 < n) {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n)
    (hd : 2 ≤ difference n j) :
    ¬ Missing (staircase hn) (first n j - 2) ∧
    ¬ Missing (staircase hn) (last n j + 2) := by
  obtain ⟨lo, hi, b⟩ := endpoints hn hj hjn hd
  exact block_neighbors_not_missing _ (separated hn) _ _ _ lo hi b

theorem run_zero {j y : ℕ} (h : InRun n j y) :
    1 ≤ y ∧ y < n ∧ difference n y = 0 := by
  have hn : 0 < n := Nat.lt_of_lt_of_le h.1 h.2.1
  have hm := block_missing _ _ _ ((inRun_iff hn j y).1 h)
  exact ⟨hm.1, hm.2.1, (missing_iff hn hm.1 (Nat.le_of_lt hm.2.1)).1 hm⟩

theorem inverse_root (hn : 0 < n) (y : MissingLevel (staircase hn)) :
    firstAbove (staircase hn) y = root n y.1 + 1 := by
  obtain ⟨r, _, hl, hr⟩ := missing_skip _ _ y.2
  have h := firstAbove_crossing _ y r hl hr
  change ceiling n r = y.1 - 1 at hl
  change ceiling n (r + 1) = y.1 + 1 at hr
  have h₁ := ceiling_le_iff hn y.1 r
  have h₂ := ceiling_le_iff hn y.1 (r + 1)
  omega

theorem inverse_formula (hn : 0 < n) (y : MissingLevel (staircase hn)) :
    (inverseLevel _ y).1 =
      (ceiling n (n - root n y.1), n - root n y.1) := by
  unfold inverseLevel
  simp only [inverse_root hn y, Nat.add_sub_cancel]
  rfl

theorem partition (hn : 0 < n) {y : ℕ} (hy : 1 ≤ y) (hyn : y ≤ n) :
    difference n y = 0 ↔ ∃! j, InRun n j y := by
  constructor
  · intro h
    obtain ⟨r, _, hr⟩ := missing_inverse _ _ ((missing_iff hn hy hyn).2 h)
    dsimp only at hr
    let j := (staircase hn).c (n - r)
    have hb : Block (staircase hn) j y := ⟨n-r, hr.1, hr.2.symm⟩
    refine ⟨j, (inRun_iff hn j y).2 hb, ?_⟩
    intro j' hj'
    exact block_unique _ _ _ y ((inRun_iff hn _ y).1 hj') hb
  · rintro ⟨j, h, _⟩
    exact (run_zero h).2.2

/-- The original subsequence, including the allowed start and the
two endpoints of its maximal run. -/
def original (n l : ℕ) : ℕ := difference n (2 * l)

def start (n l : ℕ) : ℕ := (n + 1) / 2 + l - root n (2 * l)

theorem odd_block {N l : ℕ} (hodd : n = 2 * N + 1)
    (hl : 1 ≤ l) (hlN : l ≤ N) (hd : 2 ≤ original n l) :
    1 ≤ start n l ∧ start n l + (original n l - 2) ≤ N ∧
    ∀ t ≤ original n l - 2, original n (start n l + t) = 0 := by
  have hn : 0 < n := by omega
  have h₁ : 1 ≤ 2 * l := by omega
  have h₂ : 2 * l ≤ n := by omega
  unfold original at *
  obtain ⟨hL,hU,he,hp⟩ := run_bounds hn h₁ h₂ hd
  have hF : first n (2 * l) = 2 * start n l := by
    unfold first imageLevel start
    omega
  refine ⟨by omega, by omega, ?_⟩
  intro t ht
  have h : InRun n (2 * l) (2 * (start n l + t)) :=
    ⟨h₁,h₂,hd,by omega,by omega,by omega⟩
  exact (run_zero h).2.2

end Square
end Blocks
