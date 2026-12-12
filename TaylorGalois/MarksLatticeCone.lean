/-
Portions adapted from Mathlib.Algebra.Module.ZLattice.Covolume.
Copyright (c) 2024 Xavier Roblot. Released under Apache 2.0 license.
-/
import TaylorGalois.MarksLattice

/-!
# Lattice points counted by a homogeneous function on a cone

Changing dilation parameter to height gives the exponent 1 - 1/d.
-/

noncomputable section
namespace TaylorGalois.Marks
open MeasureTheory Bornology Module Metric Filter Asymptotics
open scoped Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Set E} {F : E → ℝ}

/-- The scaling identity used in the covolume argument. -/
theorem scale_sublevel {d : ℕ} (hX : ∀ ⦃x⦄ ⦃r : ℝ⦄, x ∈ X → 0 < r → r • x ∈ X)
    (hF : ∀ x ⦃r : ℝ⦄, 0 ≤ r → F (r • x) = r^d * F x) {t : ℝ} (ht : 0 < t) :
    t • {x ∈ X | F x ≤ 1} = {x ∈ X | F x ≤ t^d} := by
  ext x
  simp_rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne', Set.mem_ofPred_eq,
    hF _ (inv_pos.mpr ht).le, inv_pow, inv_mul_le_iff₀ (pow_pos ht _), mul_one,
    and_congr_left_iff]
  intro _
  exact ⟨fun h => (smul_inv_smul₀ ht.ne' x) ▸ hX h ht,fun h => hX h (inv_pos.mpr ht)⟩

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [Measure.IsAddHaarMeasure μ]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

theorem cone_count (hX : ∀ ⦃x⦄ ⦃r : ℝ⦄, x ∈ X → 0 < r → r • x ∈ X)
    (hF : ∀ x ⦃r : ℝ⦄, 0 ≤ r → F (r • x) = r ^ finrank ℝ E * F x)
    (hb : IsBounded {x ∈ X | F x ≤ 1}) (hm : MeasurableSet {x ∈ X | F x ≤ 1})
    (ht : ∃ C : ℝ, ∀ᶠ δ in 𝓝[>] (0:ℝ),
      μ.real (thickening δ (frontier {x ∈ X | F x ≤ 1})) ≤ C*δ) :
    (fun s : ℝ => (Nat.card ↥({x ∈ X | F x ≤ s} ∩ (L : Set E)) : ℝ) -
      μ.real {x ∈ X | F x ≤ 1} / ZLattice.covolume L μ * s) =O[atTop]
      (fun s : ℝ => s ^ (1 - (finrank ℝ E : ℝ)⁻¹)) := by
  have hd : 0 < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hlim := tendsto_rpow_atTop (inv_pos.mpr hd)
  refine ((lattice_count μ L hb hm ht).comp_tendsto hlim).congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with s hs
    rw [Function.comp_apply,scale_sublevel hX hF (Real.rpow_pos_of_pos hs _),
      ← Real.rpow_natCast,Real.rpow_inv_rpow hs.le hd.ne']
  · filter_upwards [eventually_gt_atTop 0] with s hs
    rw [Function.comp_apply,← Real.rpow_natCast,← Real.rpow_mul hs.le,
      Nat.cast_sub (show 1 ≤ finrank ℝ E from Module.finrank_pos), Nat.cast_one,
      mul_sub,inv_mul_cancel₀ hd.ne',mul_one]

end TaylorGalois.Marks
