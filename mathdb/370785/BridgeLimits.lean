import FloorLimits
import Principia.MathDB.Problem370789

/-!
# The four limits in the original Principia definitions

The proof uses only the elementary residue mean, the lattice reduction and
the two modules already in the Principia tree. No class-number theory enters.
-/
namespace Principia.MathDB.ChamberlandDilcher
open Principia.MathDB.Problem357173
open Filter Topology Finset

theorem archived_floor_sum (n : ℕ) :
    P370788.floorSum n = firstFloors n (n / 4) := by
  unfold P370788.floorSum P370788.nu firstFloors
  symm
  refine sum_bij' (fun i _ => i+1) (fun j _ => j-1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_Icc, mem_range] at *
    omega
  · intro j hj
    simp only [mem_Icc, mem_range] at *
    omega
  · intro i _
    omega
  · intro j hj
    simp only [mem_Icc] at hj
    omega
  · intro i _
    rfl

theorem archived_defect (n : ℕ) :
    (P370788.f n : ℝ) = quarterDefect n := by
  rw [P370788.f, archived_floor_sum, quarterDefect]
  push_cast
  rfl

theorem archived75 (s : ℕ) (hs : s < 4) :
    Tendsto (fun n : ℕ => (P370789.f (4*n+s) : ℝ) / ((4*n+s : ℕ) : ℝ))
      atTop (𝓝 ((1-(s:ℝ))/8)) := by
  simp only [P370789.f, archived_defect]
  exact quarter_progression s hs

theorem archived75_literal :
    Tendsto (fun n : ℕ => (P370789.f (4*n+2) : ℝ) / ((4*n+3 : ℕ) : ℝ))
      atTop (𝓝 (-1/8)) := by
  apply P370789.printed_limit
  simp only [P370789.f, archived_defect]
  exact corrected75.2.2.1

theorem archived75_refutation :
    ¬ Tendsto (fun n : ℕ => (P370789.f (4*n+2) : ℝ) / ((4*n+3 : ℕ) : ℝ))
      atTop (𝓝 (-1/4)) := by
  intro h
  exact P370789.printed_ne_claimed (tendsto_nhds_unique archived75_literal h)

end Principia.MathDB.ChamberlandDilcher
