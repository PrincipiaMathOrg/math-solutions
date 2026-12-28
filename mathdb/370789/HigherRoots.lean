import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# The two finite counts for higher roots

For every positive integer exponent and positive scale Q we count the
lattice points at and below the power graph, then compare two classes of
row indices. The upper representative places exact multiples at the
right endpoint. See HigherRoots.pdf, equations (13) and (21).
-/

namespace HigherRoots

/-- Arithmetic floor of the `ell`-th root; distinct from Mathlib's
    `Nat.floorRoot`, which is defined through prime factorization. -/
def floorRoot (ell x : ℕ) : ℕ :=
  Nat.findGreatest (fun k => k ^ ell ≤ x) x

theorem floorRoot_spec (ell x : ℕ) (hell : 0 < ell) :
    floorRoot ell x ^ ell ≤ x := by
  unfold floorRoot
  exact Nat.findGreatest_spec (P := fun k => k ^ ell ≤ x) (m := 0) (n := x)
    (Nat.zero_le _) (by simp [hell.ne'])

theorem le_floorRoot_iff (ell x k : ℕ) (hell : 0 < ell) :
    k ≤ floorRoot ell x ↔ k ^ ell ≤ x := by
  constructor
  · intro hk
    exact (Nat.pow_le_pow_left hk ell).trans (floorRoot_spec ell x hell)
  · intro hk
    unfold floorRoot
    apply Nat.le_findGreatest
    · by_cases hz : k = 0
      · simp [hz]
      · exact (le_self_pow (by omega : 1 ≤ k) hell.ne').trans hk
    · exact hk

theorem floorRoot_le (ell x : ℕ) : floorRoot ell x ≤ x := by
  exact Nat.findGreatest_le x

theorem floorRoot_endpoint (ell x : ℕ) (hell : 0 < ell) :
    floorRoot ell x ^ ell ≤ x ∧ x < (floorRoot ell x + 1) ^ ell := by
  constructor
  · exact floorRoot_spec ell x hell
  · by_contra h
    have hh : (floorRoot ell x + 1) ^ ell ≤ x := by omega
    have hle := (le_floorRoot_iff ell x (floorRoot ell x + 1) hell).mpr hh
    omega

private theorem div_threshold (a Q j : ℕ) (ha : 0 < a) (hQ : 0 < Q) :
    a ≤ Q * j ↔ (a - 1) / Q < j := by
  rw [Nat.div_lt_iff_lt_mul hQ, mul_comm j Q]
  have hs : a - 1 + 1 = a := Nat.sub_add_cancel (by omega)
  omega

private theorem column_card (M a Q : ℕ) (ha : 0 < a) (hQ : 0 < Q)
    (ham : a ≤ Q * M) :
    ((Finset.Icc 1 M).filter (fun j => a ≤ Q * j)).card = M - (a - 1) / Q := by
  let t := (a - 1) / Q
  have htM : t < M := (div_threshold a Q M ha hQ).mp ham
  have heq : (Finset.Icc 1 M).filter (fun j => a ≤ Q * j) =
      Finset.Ioc t M := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨_, hjM⟩, haj⟩
      exact ⟨(div_threshold a Q j ha hQ).mp haj, hjM⟩
    · rintro ⟨htj, hjM⟩
      have hjpos : 1 ≤ j := Nat.succ_le_iff.mpr
        (lt_of_le_of_lt (Nat.zero_le t) htj)
      exact ⟨⟨hjpos, hjM⟩, (div_threshold a Q j ha hQ).mpr htj⟩
  rw [heq, Nat.card_Ioc]

private theorem column_arithmetic (M a Q : ℕ) (ha : 0 < a) (hQ : 0 < Q)
    (ham : a ≤ Q * M) :
    Q * (M - (a - 1) / Q) + a =
      Q * M + a % Q + if Q ∣ a then Q else 0 := by
  let t := (a - 1) / Q
  let r := (a - 1) % Q
  have htM : t ≤ M := Nat.le_of_lt ((div_threshold a Q M ha hQ).mp ham)
  have hrlt : r < Q := Nat.mod_lt _ hQ
  have hdecomp : a = Q * t + (r + 1) := by
    have hdiv := Nat.mod_add_div (a - 1) Q
    have ha1 : a - 1 + 1 = a := Nat.sub_add_cancel (by omega)
    dsimp [t, r]
    omega
  have hmul : Q * (M - t) + Q * t = Q * M := by
    calc
      Q * (M - t) + Q * t = Q * ((M - t) + t) := by ring
      _ = Q * M := by rw [Nat.sub_add_cancel htM]
  have hleft : Q * (M - t) + a = Q * M + (r + 1) := by
    omega
  by_cases heq : r + 1 = Q
  · have hd : Q ∣ a := by
      refine ⟨t + 1, ?_⟩
      rw [hdecomp, heq]
      ring
    have hmod : a % Q = 0 := Nat.mod_eq_zero_of_dvd hd
    simpa [t, hd, hmod, heq] using hleft
  · have hlt : r + 1 < Q := by omega
    have hmod : a % Q = r + 1 := by
      rw [hdecomp]
      simp [Nat.add_mod, Nat.mod_eq_of_lt hlt]
    have hnd : ¬ Q ∣ a := by
      intro hd
      have hz : a % Q = 0 := Nat.mod_eq_zero_of_dvd hd
      omega
    simpa [t, hnd, hmod] using hleft

/-- Exact double count of lattice points below the power graph. -/
theorem row_column_count (M Q ell : ℕ) (hQ : 0 < Q) (hell : 0 < ell) :
    (∑ j ∈ Finset.Icc 1 M, floorRoot ell (Q * j)) =
      ∑ k ∈ Finset.Icc 1 (floorRoot ell (Q * M)),
        (M - (k ^ ell - 1) / Q) := by
  let m := floorRoot ell (Q * M)
  have hrow (j : ℕ) (hj : j ∈ Finset.Icc 1 M) :
      (∑ k ∈ Finset.Icc 1 m, if k ^ ell ≤ Q * j then 1 else 0) =
        floorRoot ell (Q * j) := by
    let r := floorRoot ell (Q * j)
    have hrm : r ≤ m := (le_floorRoot_iff ell (Q * M) r hell).mpr
      ((floorRoot_spec ell (Q * j) hell).trans
        (Nat.mul_le_mul_left Q (Finset.mem_Icc.mp hj).2))
    have heq : (Finset.Icc 1 m).filter (fun k => k ^ ell ≤ Q * j) =
        Finset.Icc 1 r := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hk1, _⟩, hpow⟩
        exact ⟨hk1, (le_floorRoot_iff ell (Q * j) k hell).mpr hpow⟩
      · rintro ⟨hk1, hkr⟩
        exact ⟨⟨hk1, hkr.trans hrm⟩,
          (le_floorRoot_iff ell (Q * j) k hell).mp hkr⟩
    calc
      (∑ k ∈ Finset.Icc 1 m, if k ^ ell ≤ Q * j then 1 else 0) =
          ((Finset.Icc 1 m).filter (fun k => k ^ ell ≤ Q * j)).card := by
            rw [Finset.card_filter]
      _ = (Finset.Icc 1 r).card := by rw [heq]
      _ = r := by simp [Nat.card_Icc]
  have hcolumn (k : ℕ) (hk : k ∈ Finset.Icc 1 m) :
      (∑ j ∈ Finset.Icc 1 M, if k ^ ell ≤ Q * j then 1 else 0) =
        M - (k ^ ell - 1) / Q := by
    have hkpos : 0 < k ^ ell := pow_pos (Finset.mem_Icc.mp hk).1 ell
    have hkm : k ^ ell ≤ Q * M :=
      (le_floorRoot_iff ell (Q * M) k hell).mp (Finset.mem_Icc.mp hk).2
    calc
      (∑ j ∈ Finset.Icc 1 M, if k ^ ell ≤ Q * j then 1 else 0) =
          ((Finset.Icc 1 M).filter (fun j => k ^ ell ≤ Q * j)).card := by
            rw [Finset.card_filter]
      _ = M - (k ^ ell - 1) / Q := column_card M (k ^ ell) Q hkpos hQ hkm
  calc
    (∑ j ∈ Finset.Icc 1 M, floorRoot ell (Q * j)) =
        ∑ j ∈ Finset.Icc 1 M,
          ∑ k ∈ Finset.Icc 1 m, if k ^ ell ≤ Q * j then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro j hj
            exact (hrow j hj).symm
    _ = ∑ k ∈ Finset.Icc 1 m,
          ∑ j ∈ Finset.Icc 1 M, if k ^ ell ≤ Q * j then 1 else 0 :=
          Finset.sum_comm
    _ = ∑ k ∈ Finset.Icc 1 m, (M - (k ^ ell - 1) / Q) := by
          apply Finset.sum_congr rfl
          intro k hk
          exact hcolumn k hk

/-- Integer form of the column identity, including equality on the graph. -/
theorem higher_root_exact (M Q ell : ℕ) (hQ : 0 < Q) (hell : 0 < ell) :
    Q * (∑ j ∈ Finset.Icc 1 M, floorRoot ell (Q * j)) +
      (∑ k ∈ Finset.Icc 1 (floorRoot ell (Q * M)), k ^ ell) =
    Q * M * floorRoot ell (Q * M) +
      (∑ k ∈ Finset.Icc 1 (floorRoot ell (Q * M)), k ^ ell % Q) +
      Q * ((Finset.Icc 1 (floorRoot ell (Q * M))).filter
        (fun k => Q ∣ k ^ ell)).card := by
  let m := floorRoot ell (Q * M)
  have hr := row_column_count M Q ell hQ hell
  have hper (k : ℕ) (hk : k ∈ Finset.Icc 1 m) :
      Q * (M - (k ^ ell - 1) / Q) + k ^ ell =
        Q * M + k ^ ell % Q + if Q ∣ k ^ ell then Q else 0 := by
    have hkpos : 0 < k ^ ell := pow_pos (Finset.mem_Icc.mp hk).1 ell
    have hkm : k ^ ell ≤ Q * M :=
      (le_floorRoot_iff ell (Q * M) k hell).mp (Finset.mem_Icc.mp hk).2
    exact column_arithmetic M (k ^ ell) Q hkpos hQ hkm
  calc
    Q * (∑ j ∈ Finset.Icc 1 M, floorRoot ell (Q * j)) +
      (∑ k ∈ Finset.Icc 1 m, k ^ ell) =
        ∑ k ∈ Finset.Icc 1 m, (Q * (M - (k ^ ell - 1) / Q) + k ^ ell) := by
          rw [hr, Finset.mul_sum, Finset.sum_add_distrib]
    _ = ∑ k ∈ Finset.Icc 1 m,
          (Q * M + k ^ ell % Q + if Q ∣ k ^ ell then Q else 0) := by
            apply Finset.sum_congr rfl
            intro k hk
            exact hper k hk
    _ = Q * M * m + (∑ k ∈ Finset.Icc 1 m, k ^ ell % Q) +
          Q * ((Finset.Icc 1 m).filter (fun k => Q ∣ k ^ ell)).card := by
            simp [Finset.sum_add_distrib, Finset.sum_ite, Nat.card_Icc,
              Finset.sum_const, mul_comm, mul_assoc]

/-- Number of positive indices `s + q*t ≤ M`, assuming `s ≤ M`. -/
def classLength (M q s : ℕ) : ℕ := (M - s) / q + 1

/-- The positive indices in the class represented by `s`, with `1 ≤ s ≤ q`. -/
def classIndices (M q s : ℕ) : Finset ℕ :=
  (Finset.range (classLength M q s)).image (fun t => s + q * t)

def classRootSum (M Q ell q s : ℕ) : ℕ :=
  ∑ j ∈ classIndices M q s, floorRoot ell (Q * j)

def upperResidue (a T : ℕ) : ℕ := 1 + (a - 1) % T

def transferCount (m ell q Q r : ℕ) : ℕ :=
  ((Finset.Icc 1 m).filter
    (fun k => upperResidue (k ^ ell) (q * Q) ≤ r * Q)).card

private theorem index_bound_iff (M q s t : ℕ) (hsM : s ≤ M) (hq : 0 < q) :
    t < classLength M q s ↔ s + q * t ≤ M := by
  unfold classLength
  rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hq]
  rw [mul_comm t q]
  omega

private theorem index_injective (q s : ℕ) (hq : 0 < q) :
    Function.Injective (fun t : ℕ => s + q * t) := by
  intro t u h
  exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel h)

private theorem classIndices_card (M q s : ℕ) (hq : 0 < q) :
    (classIndices M q s).card = classLength M q s := by
  unfold classIndices
  rw [Finset.card_image_of_injective _ (index_injective q s hq), Finset.card_range]

private theorem classIndices_mem_iff (M q s j : ℕ) (hsM : s ≤ M) (hq : 0 < q) :
    j ∈ classIndices M q s ↔ ∃ t : ℕ, j = s + q * t ∧ j ≤ M := by
  constructor
  · intro hj
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
    exact ⟨t, rfl, (index_bound_iff M q s t hsM hq).mp (Finset.mem_range.mp ht)⟩
  · rintro ⟨t, rfl, hj⟩
    apply Finset.mem_image.mpr
    exact ⟨t, Finset.mem_range.mpr ((index_bound_iff M q s t hsM hq).mpr hj), rfl⟩

/-- The progression representation is exactly the positive residue class. -/
theorem classIndices_eq_residue_filter (M q s : ℕ)
    (hs : 1 ≤ s ∧ s ≤ q) (hqM : q ≤ M) :
    classIndices M q s =
      (Finset.Icc 1 M).filter (fun j => j % q = s % q) := by
  have hq : 0 < q := by omega
  have hsM : s ≤ M := hs.2.trans hqM
  ext j
  rw [classIndices_mem_iff M q s j hsM hq]
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨t, rfl, hjM⟩
    refine ⟨⟨by omega, hjM⟩, ?_⟩
    simp [Nat.add_mod]
  · rintro ⟨⟨hj1, hjM⟩, hmod⟩
    by_cases hsq : s = q
    · subst s
      have hjmod : j % q = 0 := by simpa using hmod
      have hdiv := Nat.mod_add_div j q
      have hb : 0 < j / q := by
        by_contra hh
        have hz : j / q = 0 := Nat.eq_zero_of_not_pos hh
        rw [hjmod, hz] at hdiv
        simp at hdiv
        omega
      refine ⟨j / q - 1, ?_, hjM⟩
      have hb' : j / q - 1 + 1 = j / q := Nat.sub_add_cancel hb
      have hj : j = q * (j / q) := by omega
      calc
        j = q * (j / q) := hj
        _ = q * ((j / q - 1) + 1) := by rw [hb']
        _ = q + q * (j / q - 1) := by ring
    · have hslt : s < q := by omega
      have hsmod : s % q = s := Nat.mod_eq_of_lt hslt
      have hjmod : j % q = s := by simpa [hsmod] using hmod
      refine ⟨j / q, ?_, hjM⟩
      have hdiv := Nat.mod_add_div j q
      omega

private theorem threshold_decomposition (a T : ℕ) :
    a - 1 = T * ((a - 1) / T) + (a - 1) % T := by
  have h := Nat.mod_add_div (a - 1) T
  omega

private theorem below_threshold_iff (a q Q s t : ℕ)
    (ha : 0 < a) (hq : 0 < q) (hQ : 0 < Q)
    (hs : 1 ≤ s ∧ s ≤ q) :
    Q * (s + q * t) < a ↔
      t < (a - 1) / (q * Q) ∨
        (t = (a - 1) / (q * Q) ∧
          s * Q ≤ (a - 1) % (q * Q)) := by
  let T := q * Q
  let h := (a - 1) / T
  let v := (a - 1) % T
  have hT : 0 < T := mul_pos hq hQ
  have hv : v < T := Nat.mod_lt _ hT
  have hsq : s * Q ≤ T := Nat.mul_le_mul_right Q hs.2
  have hdec : a - 1 = T * h + v := threshold_decomposition a T
  have ha1 : a - 1 + 1 = a := Nat.sub_add_cancel (by omega)
  have hrew : Q * (s + q * t) = s * Q + T * t := by dsimp [T]; ring
  rw [hrew]
  change s * Q + T * t < a ↔
      t < h ∨ (t = h ∧ s * Q ≤ v)
  rcases lt_trichotomy t h with hlt | heq | hgt
  · have hmul := Nat.mul_le_mul_left T (show t + 1 ≤ h by omega)
    have hmul' : T * t + T ≤ T * h := by simpa [Nat.mul_succ] using hmul
    constructor
    · intro _
      exact Or.inl hlt
    · intro _
      omega
  · subst t
    constructor
    · intro hbelow
      right
      constructor
      · rfl
      · omega
    · rintro (_ | ⟨_, hle⟩)
      · omega
      · omega
  · have hmul := Nat.mul_le_mul_left T (show h + 1 ≤ t by omega)
    have hmul' : T * h + T ≤ T * t := by simpa [Nat.mul_succ] using hmul
    constructor
    · intro hbelow
      omega
    · rintro (hlt | ⟨heq, _⟩)
      · omega
      · omega

private theorem below_index_count (M a q Q s : ℕ)
    (ha : 0 < a) (hq : 0 < q) (hQ : 0 < Q)
    (hs : 1 ≤ s ∧ s ≤ q) (hqM : q ≤ M) (ham : a ≤ Q * M) :
    ((Finset.range (classLength M q s)).filter
      (fun t => Q * (s + q * t) < a)).card =
      (a - 1) / (q * Q) +
        if s * Q ≤ (a - 1) % (q * Q) then 1 else 0 := by
  let c := (a - 1) / (q * Q) +
    if s * Q ≤ (a - 1) % (q * Q) then 1 else 0
  have hsM : s ≤ M := hs.2.trans hqM
  have hiff (t : ℕ) : Q * (s + q * t) < a ↔ t < c := by
    rw [below_threshold_iff a q Q s t ha hq hQ hs]
    dsimp [c]
    by_cases hcond : s * Q ≤ (a - 1) % (q * Q)
    · simp only [if_pos hcond]
      omega
    · simp only [if_neg hcond, add_zero]
      omega
  have heq : (Finset.range (classLength M q s)).filter
      (fun t => Q * (s + q * t) < a) = Finset.range c := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hbelow⟩
      exact (hiff t).mp hbelow
    · intro htc
      have hbelow := (hiff t).mpr htc
      have hindex : s + q * t ≤ M := by
        by_contra h
        have hle : M ≤ s + q * t := by omega
        have hmul := Nat.mul_le_mul_left Q hle
        omega
      exact ⟨(index_bound_iff M q s t hsM hq).mpr hindex, hbelow⟩
  rw [heq, Finset.card_range]

private theorem qualified_column_count (M a q Q s : ℕ)
    (ha : 0 < a) (hq : 0 < q) (hQ : 0 < Q)
    (hs : 1 ≤ s ∧ s ≤ q) (hqM : q ≤ M) (ham : a ≤ Q * M) :
    ((Finset.range (classLength M q s)).filter
      (fun t => a ≤ Q * (s + q * t))).card +
      ((a - 1) / (q * Q) +
        if s * Q ≤ (a - 1) % (q * Q) then 1 else 0) =
      classLength M q s := by
  let R := Finset.range (classLength M q s)
  have hcard := Finset.card_filter_add_card_filter_not
    (s := R) (p := fun t => a ≤ Q * (s + q * t))
  have heq : R.filter (fun t => ¬ a ≤ Q * (s + q * t)) =
      R.filter (fun t => Q * (s + q * t) < a) := by
    ext t
    simp only [Finset.mem_filter, not_le]
  rw [heq, Finset.card_range] at hcard
  rw [below_index_count M a q Q s ha hq hQ hs hqM ham] at hcard
  exact hcard

private theorem classRootSum_columns (M Q ell q s : ℕ)
    (_hQ : 0 < Q) (hell : 0 < ell) (hq : 0 < q)
    (hs : 1 ≤ s ∧ s ≤ q) (hqM : q ≤ M) :
    classRootSum M Q ell q s =
      ∑ k ∈ Finset.Icc 1 (floorRoot ell (Q * M)),
        ((Finset.range (classLength M q s)).filter
          (fun t => k ^ ell ≤ Q * (s + q * t))).card := by
  let n := classLength M q s
  let m := floorRoot ell (Q * M)
  have hsM : s ≤ M := hs.2.trans hqM
  have hrow (t : ℕ) (ht : t ∈ Finset.range n) :
      (∑ k ∈ Finset.Icc 1 m,
        if k ^ ell ≤ Q * (s + q * t) then 1 else 0) =
        floorRoot ell (Q * (s + q * t)) := by
    let z := floorRoot ell (Q * (s + q * t))
    have hindex : s + q * t ≤ M :=
      (index_bound_iff M q s t hsM hq).mp (Finset.mem_range.mp ht)
    have hzm : z ≤ m := (le_floorRoot_iff ell (Q * M) z hell).mpr
      ((floorRoot_spec ell (Q * (s + q * t)) hell).trans
        (Nat.mul_le_mul_left Q hindex))
    have heq : (Finset.Icc 1 m).filter
        (fun k => k ^ ell ≤ Q * (s + q * t)) = Finset.Icc 1 z := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hk1, _⟩, hpow⟩
        exact ⟨hk1, (le_floorRoot_iff ell (Q * (s + q * t)) k hell).mpr hpow⟩
      · rintro ⟨hk1, hkz⟩
        exact ⟨⟨hk1, hkz.trans hzm⟩,
          (le_floorRoot_iff ell (Q * (s + q * t)) k hell).mp hkz⟩
    calc
      (∑ k ∈ Finset.Icc 1 m,
        if k ^ ell ≤ Q * (s + q * t) then 1 else 0) =
          ((Finset.Icc 1 m).filter
            (fun k => k ^ ell ≤ Q * (s + q * t))).card := by
              rw [Finset.card_filter]
      _ = (Finset.Icc 1 z).card := by rw [heq]
      _ = z := by simp [Nat.card_Icc]
  calc
    classRootSum M Q ell q s =
        ∑ t ∈ Finset.range n, floorRoot ell (Q * (s + q * t)) := by
          unfold classRootSum classIndices
          rw [Finset.sum_image (fun a _ b _ hab => index_injective q s hq hab)]
    _ = ∑ t ∈ Finset.range n,
          ∑ k ∈ Finset.Icc 1 m,
            if k ^ ell ≤ Q * (s + q * t) then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro t ht
          exact (hrow t ht).symm
    _ = ∑ k ∈ Finset.Icc 1 m,
          ∑ t ∈ Finset.range n,
            if k ^ ell ≤ Q * (s + q * t) then 1 else 0 := Finset.sum_comm
    _ = ∑ k ∈ Finset.Icc 1 m,
          ((Finset.range n).filter
            (fun t => k ^ ell ≤ Q * (s + q * t))).card := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.card_filter]

private theorem column_transfer (M a q Q r : ℕ)
    (ha : 0 < a) (hq : 0 < q) (hQ : 0 < Q)
    (hr : 1 ≤ r ∧ r ≤ q) (hqM : q ≤ M) (ham : a ≤ Q * M) :
    ((Finset.range (classLength M q r)).filter
      (fun t => a ≤ Q * (r + q * t))).card +
      classLength M q q + 1 =
    ((Finset.range (classLength M q q)).filter
      (fun t => a ≤ Q * (q + q * t))).card +
      classLength M q r +
      if upperResidue a (q * Q) ≤ r * Q then 1 else 0 := by
  let h := (a - 1) / (q * Q)
  let v := (a - 1) % (q * Q)
  have hrv : v < q * Q := Nat.mod_lt _ (mul_pos hq hQ)
  have hqnot : ¬ q * Q ≤ v := by omega
  have hcardr := qualified_column_count M a q Q r ha hq hQ hr hqM ham
  have hcardq := qualified_column_count M a q Q q ha hq hQ
    ⟨by omega, le_refl q⟩ hqM ham
  change _ + (h + if q * Q ≤ v then 1 else 0) = _ at hcardq
  simp only [if_neg hqnot, add_zero] at hcardq
  change _ + (h + if r * Q ≤ v then 1 else 0) = _ at hcardr
  change _ + h = _ at hcardq
  by_cases hcond : r * Q ≤ v
  · have hup : ¬ upperResidue a (q * Q) ≤ r * Q := by
      unfold upperResidue
      omega
    simp only [if_pos hcond] at hcardr
    simp only [if_neg hup]
    omega
  · have hup : upperResidue a (q * Q) ≤ r * Q := by
      unfold upperResidue
      omega
    simp only [if_neg hcond, add_zero] at hcardr
    simp only [if_pos hup]
    omega

/-- Exact finite transfer between two residue-class root sums.  The
    upper residue assigns an exact multiple of `q*Q` the value `q*Q`. -/
theorem higher_root_transfer (M Q ell q r : ℕ)
    (hQ : 0 < Q) (hell : 0 < ell)
    (hr : 1 ≤ r ∧ r ≤ q) (hqM : q ≤ M) :
    classRootSum M Q ell q r +
      floorRoot ell (Q * M) * classLength M q q + floorRoot ell (Q * M) =
    classRootSum M Q ell q q +
      floorRoot ell (Q * M) * classLength M q r +
        transferCount (floorRoot ell (Q * M)) ell q Q r := by
  have hq : 0 < q := lt_of_lt_of_le (by omega : 0 < r) hr.2
  let m := floorRoot ell (Q * M)
  let S := Finset.Icc 1 m
  let A (s k : ℕ) := ((Finset.range (classLength M q s)).filter
      (fun t => k ^ ell ≤ Q * (s + q * t))).card
  have hScard : S.card = m := by simp [S, Nat.card_Icc]
  have hrcol : classRootSum M Q ell q r = ∑ k ∈ S, A r k :=
    classRootSum_columns M Q ell q r hQ hell hq hr hqM
  have hqcol : classRootSum M Q ell q q = ∑ k ∈ S, A q k :=
    classRootSum_columns M Q ell q q hQ hell hq ⟨by omega, le_refl q⟩ hqM
  have hper (k : ℕ) (hk : k ∈ S) :
      A r k + classLength M q q + 1 =
      A q k + classLength M q r +
        if upperResidue (k ^ ell) (q * Q) ≤ r * Q then 1 else 0 := by
    have hkpos : 0 < k ^ ell :=
      pow_pos (Finset.mem_Icc.mp hk).1 ell
    have hkm : k ^ ell ≤ Q * M :=
      (le_floorRoot_iff ell (Q * M) k hell).mp (Finset.mem_Icc.mp hk).2
    exact column_transfer M (k ^ ell) q Q r hkpos hq hQ hr hqM hkm
  calc
    classRootSum M Q ell q r + m * classLength M q q + m =
        ∑ k ∈ S, (A r k + classLength M q q + 1) := by
          rw [hrcol, Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp [Finset.sum_const, hScard, mul_comm]
    _ = ∑ k ∈ S, (A q k + classLength M q r +
          if upperResidue (k ^ ell) (q * Q) ≤ r * Q then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro k hk
          exact hper k hk
    _ = classRootSum M Q ell q q + m * classLength M q r +
          transferCount m ell q Q r := by
          rw [hqcol]
          simp [transferCount, S, A, Finset.sum_add_distrib,
            Finset.sum_const, Nat.card_Icc, mul_comm]

/-- The row sum and row count written directly as a congruence-class filter. -/
def residueRootSum (M Q ell q s : ℕ) : ℕ :=
  ∑ j ∈ (Finset.Icc 1 M).filter (fun j => j % q = s % q),
    floorRoot ell (Q * j)

def residueLength (M q s : ℕ) : ℕ :=
  ((Finset.Icc 1 M).filter (fun j => j % q = s % q)).card

/-- The exact transfer identity in the residue-class notation of the source. -/
theorem higher_root_transfer_residue (M Q ell q r : ℕ)
    (hQ : 0 < Q) (hell : 0 < ell)
    (hr : 1 ≤ r ∧ r ≤ q) (hqM : q ≤ M) :
    residueRootSum M Q ell q r +
      floorRoot ell (Q * M) * residueLength M q q + floorRoot ell (Q * M) =
    residueRootSum M Q ell q q +
      floorRoot ell (Q * M) * residueLength M q r +
        transferCount (floorRoot ell (Q * M)) ell q Q r := by
  have hq : 0 < q := by omega
  have h := higher_root_transfer M Q ell q r hQ hell hr hqM
  rw [← classIndices_card M q r hq, ← classIndices_card M q q hq] at h
  simp only [classRootSum] at h
  rw [classIndices_eq_residue_filter M q r hr hqM,
      classIndices_eq_residue_filter M q q ⟨by omega, le_refl q⟩ hqM] at h
  exact h

end HigherRoots
