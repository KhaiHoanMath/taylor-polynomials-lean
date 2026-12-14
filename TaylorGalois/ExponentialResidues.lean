import TaylorGalois.FrequencyTransfer
import Mathlib.Algebra.Ring.Parity

/-! # The periodic density pattern for exponential sections -/

noncomputable section
namespace TaylorGalois.Exponential
open Filter Topology Finset Frequency
open scoped Classical

variable (F : Type*) [Field F]

/-- Residues of the alternating degrees: zero, and also two when minus one is a square. -/
def alternatingResidues : Finset ℕ :=
  if IsSquare (-1 : F) then {0,2} else {0}

def alternatingDegrees : Set ℕ := {n | n%4 ∈ alternatingResidues F}

/-- The two possible alternating densities. -/
def alternatingDensity : ℝ := if IsSquare (-1 : F) then 1/2 else 1/4

theorem mem_alternatingDegrees (n : ℕ) :
    n ∈ alternatingDegrees F ↔ n%4=0 ∨ (n%4=2 ∧ IsSquare (-1 : F)) := by
  by_cases h : IsSquare (-1 : F) <;> simp [alternatingDegrees, alternatingResidues, h]

theorem alternatingResidues_subset : alternatingResidues F ⊆ range 4 := by
  by_cases h : IsSquare (-1 : F) <;> simp [alternatingResidues, h, Finset.subset_iff]

theorem alternatingResidues_card_density :
    ((alternatingResidues F).card : ℝ) / 4 = alternatingDensity F := by
  by_cases h : IsSquare (-1 : F) <;>
    norm_num [alternatingResidues, alternatingDensity, h]

theorem alternatingDegrees_density :
    Tendsto (proportion (alternatingDegrees F)) atTop (𝓝 (alternatingDensity F)) := by
  have h := periodic_density (q := 4) (by omega) (alternatingResidues F)
    (alternatingResidues_subset F)
  change Tendsto (proportion (alternatingDegrees F)) atTop
    (𝓝 (((alternatingResidues F).card : ℝ) / 4)) at h
  rwa [alternatingResidues_card_density] at h

/-- A finite change in a set of degrees preserves its ordinary mean limit. -/
theorem proportion_tendsto_of_eventually_iff {B D : Set ℕ} {a : ℝ}
    (h : ∀ᶠ n in atTop, n ∈ B ↔ n ∈ D)
    (hd : Tendsto (proportion D) atTop (𝓝 a)) :
    Tendsto (proportion B) atTop (𝓝 a) := by
  apply tendsto_of_error (y := proportion D) ?_ hd
  apply tendsto_mean_sub_of_eventuallyEq
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h] with n hn
  simp [digit, hn]

theorem proportion_univ_tendsto :
    Tendsto (proportion (Set.univ : Set ℕ)) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change 1 = mean (digit Set.univ) n
  have hd : digit Set.univ = fun _ => (1 : ℝ) := by funext j; simp [digit]
  rw [hd, mean_const _ hn]

end TaylorGalois.Exponential
