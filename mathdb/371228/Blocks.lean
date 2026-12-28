import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Order.Basic
import Mathlib.Logic.Equiv.Basic

/-!
# Reflection of a finite monotone staircase

All levels are treated uniformly. A flat edge at level `j` reflects to a
crossing edge that omits level `y = n + j + 1 - 2*k`. The proof does not
assume an analytic formula for the staircase.
-/

namespace Blocks

structure Staircase (n : ℕ) where
  c : ℕ → ℕ
  positive : 0 < n
  mono : ∀ ⦃a b : ℕ⦄, a ≤ b → c a ≤ c b
  at_zero : c 0 = 0
  at_end : c n = n
  at_one : 0 < c 1
  reflection : ∀ k ≤ n, c (n - k) + 2 * k = n + c k

variable {n : ℕ} (S : Staircase n)

def Flat (j k : ℕ) : Prop :=
  1 ≤ j ∧ j ≤ n ∧ 1 ≤ k ∧ k ≤ n ∧
  S.c (k - 1) = j ∧ S.c k = j

def Missing (y : ℕ) : Prop :=
  1 ≤ y ∧ y < n ∧ ∀ k ≤ n, S.c k ≠ y

def imageLevel (j k : ℕ) : ℕ := n + j + 1 - 2 * k

theorem gap (r : ℕ) (hr : r < n) :
    S.c (r + 1) ≤ S.c r + 2 := by
  have h₁ := S.reflection r (by omega)
  have h₂ := S.reflection (r + 1) (by omega)
  have hm : S.c (n - (r + 1)) ≤ S.c (n - r) := S.mono (by omega)
  omega

theorem flat_reflect (j k : ℕ) (h : Flat S j k) :
    let y := imageLevel (n := n) j k
    1 ≤ y ∧ y < n ∧
    S.c (n - k) = y - 1 ∧ S.c (n - k + 1) = y + 1 := by
  rcases h with ⟨hj1, hjN, hk1, hkN, hleft, hright⟩
  have h₁ := S.reflection k hkN
  have h₂ := S.reflection (k - 1) (by omega)
  have hi : n - (k - 1) = n - k + 1 := by omega
  rw [hi, hleft] at h₂
  rw [hright] at h₁
  have hle : S.c (n - k + 1) ≤ n := by
    calc
      S.c (n - k + 1) ≤ S.c n := S.mono (by omega)
      _ = n := S.at_end
  dsimp [imageLevel]
  omega

theorem flat_missing (j k : ℕ) (h : Flat S j k) :
    Missing S (imageLevel (n := n) j k) := by
  have hr := flat_reflect S j k h
  dsimp at hr
  rcases hr with ⟨hpos, hbound, hleft, hright⟩
  refine ⟨hpos, hbound, ?_⟩
  intro t ht heq
  by_cases hside : t ≤ n - k
  · have hm := S.mono hside
    omega
  · have hs : n - k + 1 ≤ t := by omega
    have hm := S.mono hs
    omega

theorem missing_skip (y : ℕ) (h : Missing S y) :
    ∃ r < n, S.c r = y - 1 ∧ S.c (r + 1) = y + 1 := by
  rcases h with ⟨hy1, hyn, habsent⟩
  have hn : y < S.c n := by rw [S.at_end]; omega
  have hex : ∃ t : ℕ, y < S.c t := ⟨n, hn⟩
  let t := Nat.find hex
  have hts : y < S.c t := Nat.find_spec hex
  have htle : t ≤ n := Nat.find_min' hex hn
  have htpos : 1 ≤ t := by
    by_contra hzero
    have ht0 : t = 0 := by omega
    rw [ht0, S.at_zero] at hts
    omega
  have hprev : S.c (t - 1) ≤ y := by
    have hlt : t - 1 < t := by omega
    have hnot := Nat.find_min hex hlt
    omega
  have hprev_ne : S.c (t - 1) ≠ y := habsent (t - 1) (by omega)
  have hindex : t - 1 + 1 = t := by omega
  have hstep : S.c t ≤ S.c (t - 1) + 2 := by
    simpa only [hindex] using gap S (t - 1) (by omega)
  have hleft : S.c (t - 1) = y - 1 := by omega
  have hright : S.c t = y + 1 := by omega
  refine ⟨t - 1, by omega, hleft, ?_⟩
  simpa only [hindex] using hright

/-- The inverse at an explicitly specified crossing edge. -/
theorem crossing_inverse (y r : ℕ) (h : Missing S y)
    (hr : r < n) (hleft : S.c r = y - 1)
    (hright : S.c (r + 1) = y + 1) :
    let k := n - r
    let j := S.c k
    Flat S j k ∧ imageLevel (n := n) j k = y := by
  rcases h with ⟨hy1, hyn, _⟩
  let k := n - r
  let j := S.c k
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hkN : k ≤ n := by dsimp [k]; omega
  have hprev : n - (r + 1) = k - 1 := by dsimp [k]; omega
  have hrefl := S.reflection r (by omega)
  have hreflprev := S.reflection (r + 1) (by omega)
  rw [hleft] at hrefl
  rw [hprev, hright] at hreflprev
  have hj1 : 1 ≤ j := by
    exact lt_of_lt_of_le S.at_one (S.mono hk1)
  have hjN : j ≤ n := by
    calc
      j ≤ S.c n := S.mono hkN
      _ = n := S.at_end
  have hkr : k + r = n := by dsimp [k]; omega
  have hck : j + 2 * r = n + y - 1 := by
    dsimp [j, k] at hrefl ⊢
    omega
  have hckprev : S.c (k - 1) + 2 * (r + 1) = n + y + 1 := by omega
  change Flat S j k ∧ imageLevel (n := n) j k = y
  constructor
  · exact ⟨hj1, hjN, hk1, hkN, by omega, rfl⟩
  · dsimp [imageLevel]
    omega

theorem missing_inverse (y : ℕ) (h : Missing S y) :
    ∃ r < n,
      let k := n - r
      let j := S.c k
      Flat S j k ∧ imageLevel (n := n) j k = y := by
  obtain ⟨r, hr, hleft, hright⟩ := missing_skip S y h
  exact ⟨r, hr, crossing_inverse S y r h hr hleft hright⟩

theorem reflected_unique (j₁ k₁ j₂ k₂ : ℕ)
    (h₁ : Flat S j₁ k₁) (h₂ : Flat S j₂ k₂)
    (heq : imageLevel (n := n) j₁ k₁ = imageLevel (n := n) j₂ k₂) :
    j₁ = j₂ ∧ k₁ = k₂ := by
  have hreflect₁ := flat_reflect S j₁ k₁ h₁
  have hreflect₂ := flat_reflect S j₂ k₂ h₂
  dsimp at hreflect₁ hreflect₂
  rcases hreflect₁ with ⟨_, _, hleft₁, hright₁⟩
  rcases hreflect₂ with ⟨_, _, hleft₂, hright₂⟩
  have hk₁ : k₁ ≤ n := h₁.2.2.2.1
  have hk₂ : k₂ ≤ n := h₂.2.2.2.1
  have hfirst : n - k₁ = n - k₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm := S.mono (show n - k₁ + 1 ≤ n - k₂ by omega)
      omega
    · have hm := S.mono (show n - k₂ + 1 ≤ n - k₁ by omega)
      omega
  have hk : k₁ = k₂ := by omega
  have hv₁ : S.c k₁ = j₁ := h₁.2.2.2.2.2
  have hv₂ : S.c k₂ = j₂ := h₂.2.2.2.2.2
  constructor
  · rw [hk] at hv₁
    omega
  · exact hk

def SurplusUnit : Type := { p : ℕ × ℕ // Flat S p.1 p.2 }
def MissingLevel : Type := { y : ℕ // Missing S y }

/-- The first index whose staircase value exceeds a missing level. -/
noncomputable def firstAbove (y : MissingLevel S) : ℕ :=
  Nat.find (show ∃ t : ℕ, y.1 < S.c t from by
    refine ⟨n, ?_⟩
    rw [S.at_end]
    exact y.2.2.1)

theorem firstAbove_crossing (y : MissingLevel S) (r : ℕ)
    (hleft : S.c r = y.1 - 1)
    (hright : S.c (r + 1) = y.1 + 1) :
    firstAbove S y = r + 1 := by
  let hex : ∃ t : ℕ, y.1 < S.c t := ⟨n, by
    rw [S.at_end]
    exact y.2.2.1⟩
  have hspec : y.1 < S.c (firstAbove S y) := by
    unfold firstAbove
    exact Nat.find_spec hex
  have hmin : firstAbove S y ≤ r + 1 := by
    unfold firstAbove
    exact Nat.find_min' hex (by omega)
  have hge : r + 1 ≤ firstAbove S y := by
    by_contra hlt
    have hm := S.mono (show firstAbove S y ≤ r by omega)
    omega
  omega

/-- Explicit inverse: reflect the first crossing beyond the missing level. -/
noncomputable def inverseLevel (y : MissingLevel S) : SurplusUnit S :=
  ⟨⟨S.c (n - (firstAbove S y - 1)), n - (firstAbove S y - 1)⟩, by
    classical
    let hskip := missing_skip S y.1 y.2
    let r₀ := Classical.choose hskip
    obtain ⟨hr₀, hleft, hright⟩ := Classical.choose_spec hskip
    have hfirst : firstAbove S y = r₀ + 1 :=
      firstAbove_crossing S y r₀ hleft hright
    have hrr : firstAbove S y - 1 = r₀ := by omega
    have hdata := crossing_inverse S y.1 r₀ y.2 hr₀ hleft hright
    change Flat S (S.c (n - r₀)) (n - r₀) ∧
      imageLevel (n := n) (S.c (n - r₀)) (n - r₀) = y.1 at hdata
    simpa only [hrr] using hdata.1⟩

def reflectedLevel (p : SurplusUnit S) : MissingLevel S :=
  ⟨imageLevel (n := n) p.1.1 p.1.2, flat_missing S p.1.1 p.1.2 p.2⟩

theorem reflectedLevel_injective : Function.Injective (reflectedLevel S) := by
  intro p q h
  have heq : imageLevel (n := n) p.1.1 p.1.2 =
      imageLevel (n := n) q.1.1 q.1.2 := congrArg Subtype.val h
  obtain ⟨hj, hk⟩ := reflected_unique S p.1.1 p.1.2 q.1.1 q.1.2
    p.2 q.2 heq
  apply Subtype.ext
  exact Prod.ext hj hk

theorem reflectedLevel_surjective : Function.Surjective (reflectedLevel S) := by
  intro y
  obtain ⟨r, hr, hflat, heq⟩ := missing_inverse S y.1 y.2
  refine ⟨⟨⟨S.c (n - r), n - r⟩, hflat⟩, ?_⟩
  apply Subtype.ext
  exact heq

theorem reflectedLevel_inverse (y : MissingLevel S) :
    reflectedLevel S (inverseLevel S y) = y := by
  classical
  let hskip := missing_skip S y.1 y.2
  let r₀ := Classical.choose hskip
  obtain ⟨hr₀, hleft, hright⟩ := Classical.choose_spec hskip
  have hfirst : firstAbove S y = r₀ + 1 :=
    firstAbove_crossing S y r₀ hleft hright
  have hrr : firstAbove S y - 1 = r₀ := by omega
  have hdata := crossing_inverse S y.1 r₀ y.2 hr₀ hleft hright
  change Flat S (S.c (n - r₀)) (n - r₀) ∧
    imageLevel (n := n) (S.c (n - r₀)) (n - r₀) = y.1 at hdata
  apply Subtype.ext
  dsimp only [reflectedLevel, inverseLevel]
  rw [hrr]
  exact hdata.2

theorem inverseLevel_reflected (p : SurplusUnit S) :
    inverseLevel S (reflectedLevel S p) = p := by
  apply reflectedLevel_injective S
  exact reflectedLevel_inverse S (reflectedLevel S p)

noncomputable def reflectionEquiv : SurplusUnit S ≃ MissingLevel S :=
  { toFun := reflectedLevel S
    invFun := inverseLevel S
    left_inv := inverseLevel_reflected S
    right_inv := reflectedLevel_inverse S }

theorem image_parity (j k : ℕ) (h : Flat S j k) :
    (imageLevel (n := n) j k) % 2 = (n + j + 1) % 2 := by
  have hr := flat_reflect S j k h
  dsimp at hr
  rcases hr with ⟨hpos, _, _, _⟩
  dsimp [imageLevel] at *
  omega

/-- Every flat edge between two flat edges at the same height is flat. -/
theorem flat_interval (j k₁ k₂ k : ℕ)
    (h₁ : Flat S j k₁) (h₂ : Flat S j k₂)
    (hk₁ : k₁ ≤ k) (hk₂ : k ≤ k₂) : Flat S j k := by
  rcases h₁ with ⟨hj1, hjN, h1pos, _, h1left, h1right⟩
  rcases h₂ with ⟨_, _, _, h2max, h2left, h2right⟩
  have hkpos : 1 ≤ k := by omega
  have hkmax : k ≤ n := by omega
  have hmonoleft₁ : S.c (k₁ - 1) ≤ S.c (k - 1) := S.mono (by omega)
  have hmonoleft₂ : S.c (k - 1) ≤ S.c (k₂ - 1) := S.mono (by omega)
  have hmonoright₁ : S.c k₁ ≤ S.c k := S.mono hk₁
  have hmonoright₂ : S.c k ≤ S.c k₂ := S.mono hk₂
  exact ⟨hj1, hjN, hkpos, hkmax, by omega, by omega⟩

def Block (j y : ℕ) : Prop :=
  ∃ k, Flat S j k ∧ y = imageLevel (n := n) j k

theorem block_missing (j y : ℕ) (h : Block S j y) : Missing S y := by
  obtain ⟨k, hk, rfl⟩ := h
  exact flat_missing S j k hk

/-- A block consists of every other level in its finite interval. -/
theorem block_step_two (j y₁ y₂ y : ℕ)
    (h₁ : Block S j y₁) (h₂ : Block S j y₂)
    (hle₁ : y₁ ≤ y) (hle₂ : y ≤ y₂)
    (hparity : y % 2 = y₁ % 2) : Block S j y := by
  obtain ⟨k₁, hf₁, hm₁⟩ := h₁
  obtain ⟨k₂, hf₂, hm₂⟩ := h₂
  have hp₁ : 1 ≤ y₁ := (block_missing S j y₁ ⟨k₁, hf₁, hm₁⟩).1
  have hp₂ : 1 ≤ y₂ := (block_missing S j y₂ ⟨k₂, hf₂, hm₂⟩).1
  have hsum₁ : 2 * k₁ + y₁ = n + j + 1 := by
    dsimp [imageLevel] at hm₁
    omega
  have hsum₂ : 2 * k₂ + y₂ = n + j + 1 := by
    dsimp [imageLevel] at hm₂
    omega
  let k := (n + j + 1 - y) / 2
  have hbetween₁ : k₂ ≤ k := by dsimp [k]; omega
  have hbetween₂ : k ≤ k₁ := by dsimp [k]; omega
  refine ⟨k, flat_interval S j k₂ k₁ k hf₂ hf₁ hbetween₁ hbetween₂, ?_⟩
  dsimp [imageLevel, k]
  omega

/-- With known first and last flat edges, this is the exact block formula. -/
theorem block_exact_interval (j lo hi : ℕ)
    (hlo : Flat S j lo) (hhi : Flat S j hi)
    (hbound : ∀ k, Flat S j k → lo ≤ k ∧ k ≤ hi) (y : ℕ) :
    Block S j y ↔
      imageLevel (n := n) j hi ≤ y ∧
      y ≤ imageLevel (n := n) j lo ∧
      y % 2 = (n + j + 1) % 2 := by
  have hlow : Block S j (imageLevel (n := n) j hi) := ⟨hi, hhi, rfl⟩
  have hupp : Block S j (imageLevel (n := n) j lo) := ⟨lo, hlo, rfl⟩
  have hlowpos : 1 ≤ imageLevel (n := n) j hi :=
    (flat_missing S j hi hhi).1
  have hupppos : 1 ≤ imageLevel (n := n) j lo :=
    (flat_missing S j lo hlo).1
  have hlowsum : 2 * hi + imageLevel (n := n) j hi = n + j + 1 := by
    dsimp [imageLevel] at hlowpos ⊢
    omega
  have huppsum : 2 * lo + imageLevel (n := n) j lo = n + j + 1 := by
    dsimp [imageLevel] at hupppos ⊢
    omega
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨hklow, hkupper⟩ := hbound k hk
    have hpos : 1 ≤ imageLevel (n := n) j k :=
      (flat_missing S j k hk).1
    have hsum : 2 * k + imageLevel (n := n) j k = n + j + 1 := by
      dsimp [imageLevel]
      omega
    exact ⟨by omega, by omega, image_parity S j k hk⟩
  · rintro ⟨hleft, hright, hparity⟩
    apply block_step_two S j
      (imageLevel (n := n) j hi)
      (imageLevel (n := n) j lo) y hlow hupp hleft hright
    rw [image_parity S j hi hhi]
    exact hparity

theorem odd_n_even_to_even (j k : ℕ) (h : Flat S j k)
    (hn : n % 2 = 1) (hj : j % 2 = 0) :
    (imageLevel (n := n) j k) % 2 = 0 := by
  rw [image_parity S j k h]
  omega

theorem even_n_even_to_odd (j k : ℕ) (h : Flat S j k)
    (hn : n % 2 = 0) (hj : j % 2 = 0) :
    (imageLevel (n := n) j k) % 2 = 1 := by
  rw [image_parity S j k h]
  omega

theorem even_n_odd_to_even (j k : ℕ) (h : Flat S j k)
    (hn : n % 2 = 0) (hj : j % 2 = 1) :
    (imageLevel (n := n) j k) % 2 = 0 := by
  rw [image_parity S j k h]
  omega

end Blocks
