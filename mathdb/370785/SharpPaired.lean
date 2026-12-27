import FormGrowth
import FloorLimits

/-!
# The optimal linear bound for the paired floor sum

The sign convention is D/3 − A. A nonnegative additive constant is
allowed. Prime examples already rule out each endpoint in its row.
-/
namespace Principia.MathDB.Problem357173
open Filter Topology

theorem gap_class (n : ℕ) (hn : 4 ≤ n) :
    pairedGap n = ((n%4 : ℕ) : ℝ)*((n:ℝ)-1)/6 +
      (1+(epsilon (4*n-1) : ℝ))/2 + classSum (4*n-1) := by
  exact paired_class_formula n (4*n-1) (n^2/(4*n-1)) hn (by omega) rfl

/-- The limit along each prime row. Infinitude is supplied separately. -/
theorem gap_on_row (r : ℕ) :
    Tendsto (fun n : ℕ => pairedGap n / n)
      (atTop ⊓ Filter.principal {n : ℕ | n%4 = r ∧ Nat.Prime (4*n-1)}) (𝓝 ((r:ℝ)/6)) := by
  have h := (pairedGap_limit.mono_left
    (inf_le_left (b := Filter.principal {n : ℕ | n%4 = r ∧ Nat.Prime (4*n-1)}))).add
    (tendsto_const_nhds (x := (r:ℝ)/6))
  rw [zero_add] at h
  refine h.congr' ?_
  apply eventually_inf_principal.mpr
  exact Eventually.of_forall fun n hn => by simp only [hn.1, sub_add_cancel]

section Endpoints

/-- Every putative additive allowance fails arbitrarily far out. -/
theorem prime_endpoint_fails (r B : ℕ) (hr : r < 4) (C : ℝ) :
    ∃ n : ℕ, B ≤ n ∧ 4 ≤ n ∧ n % 4 = r ∧ Nat.Prime (4*n-1) ∧
      (r : ℝ)/6*n + C < pairedGap n := by
  obtain ⟨k,hk⟩ := exists_nat_gt C
  obtain ⟨n,hB,hn,hrow,hp,hk'⟩ := arbitrarily_large_classSum r k B hr
  refine ⟨n,hB,hn,hrow,hp,?_⟩
  rw [gap_class n hn, hrow]
  have he : (0:ℝ) ≤ (epsilon (4*n-1) : ℝ) := by positivity
  have hr' : (r:ℝ) ≤ 3 := by exact_mod_cast (show r ≤ 3 by omega)
  linarith

theorem primes_in_row (r : ℕ) (hr : r < 4) :
    ∃ᶠ n : ℕ in atTop, n%4 = r ∧ Nat.Prime (4*n-1) := by
  rw [frequently_atTop]
  intro B
  obtain ⟨n,hB,_,hrow,hp,_⟩ := prime_endpoint_fails r B hr 0
  exact ⟨n,hB,hrow,hp⟩

/-- The predicate P may impose any additional test that retains the primes. -/
theorem sharp_row (P : ℕ → Prop) (hP : ∀ n, Nat.Prime (4*n-1) → P n)
    (r : ℕ) (hr : r < 4) (c : ℝ) :
    (∃ C : ℝ, ∀ n : ℕ, 4 ≤ n → n%4 = r → P n → |pairedGap n| ≤ c*n+C) ↔
        (r:ℝ)/6 < c := by
  constructor
  · rintro ⟨C,hC⟩
    by_contra! hbad
    obtain ⟨n,_,hn,hrow,hp,h⟩ := prime_endpoint_fails r 4 hr C
    have hc := hC n hn hrow (hP n hp)
    have he := mul_le_mul_of_nonneg_right hbad (show (0:ℝ) ≤ n by positivity)
    linarith [le_abs_self (pairedGap n)]
  · intro hc
    obtain ⟨C,_,h⟩ := uniform_above_row r c hc
    exact ⟨C,fun n _ hrow _ => h n hrow.le⟩

theorem sharp_global (P : ℕ → Prop) (hP : ∀ n, Nat.Prime (4*n-1) → P n)
    (c : ℝ) :
    (∃ C : ℝ, ∀ n : ℕ, 4 ≤ n → P n → |pairedGap n| ≤ c*n+C) ↔
        1/2 < c := by
  constructor
  · rintro ⟨C,hC⟩
    have h := (sharp_row P hP 3 (by decide) c).mp
      ⟨C, fun n hn _ hp => hC n hn hp⟩
    norm_num at h
    linarith
  · intro hc
    obtain ⟨C,_,h⟩ := uniform_above_half c hc
    exact ⟨C,fun n _ _ => h n⟩

theorem sharp_all_integers (c : ℝ) :
    (∃ C : ℝ, ∀ n : ℕ, 4 ≤ n → |pairedGap n| ≤ c*n+C) ↔ 1/2 < c := by
  simpa using sharp_global (fun _ => True) (fun _ _ => trivial) c

theorem sharp_prime_moduli (c : ℝ) :
    (∃ C : ℝ, ∀ n : ℕ, 4 ≤ n → Nat.Prime (4*n-1) → |pairedGap n| ≤ c*n+C) ↔
        1/2 < c :=
  sharp_global (fun n => Nat.Prime (4*n-1)) (fun _ h => h) c

end Endpoints
end Principia.MathDB.Problem357173
