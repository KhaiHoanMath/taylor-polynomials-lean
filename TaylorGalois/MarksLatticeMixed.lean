/-
The identification of the ideal lattice with idealSet is adapted from
Mathlib.NumberTheory.NumberField.Ideal.Asymptotics.
Copyright (c) 2025 Xavier Roblot. Released under Apache 2.0 license.
-/
import TaylorGalois.MarksLatticeCone
import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics

/-!
# Counting in the ideal lattice in mixed space

Use the mixed embedding with its original Haar measure. The exponent
in the error term is uniform over the ideal classes of a fixed field.
-/

noncomputable section
namespace TaylorGalois.Marks
open NumberField MeasureTheory Filter Asymptotics
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open scoped nonZeroDivisors Classical Topology

variable (K : Type*) [Field K] [NumberField K]

def idealSetEquiv (J : (Ideal (𝓞 K))⁰) (s : ℝ) :
    ↥({x ∈ fundamentalCone K | mixedEmbedding.norm x ≤ s} ∩
       (idealLattice K (FractionalIdeal.mk0 K J) : Set (mixedSpace K))) ≃
      {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤ s} := by
  refine (Equiv.subtypeEquivProp ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter _ (mixedEmbedding.norm · ≤ s)).symm
  ext
  simp_rw [mem_idealSet, Set.mem_inter_iff, SetLike.mem_coe, mem_idealLattice,
    FractionalIdeal.coe_mk0]
  constructor
  · rintro ⟨⟨hx,hx'⟩,_,⟨a,ha,rfl⟩,rfl⟩
    exact ⟨⟨hx,a,ha,rfl⟩,hx'⟩
  · rintro ⟨⟨hx,a,ha,rfl⟩,hx'⟩
    exact ⟨⟨hx,hx'⟩,(a:K),by simp [ha],rfl⟩

theorem idealSet_count (h : ∃ C : ℝ, ∀ᶠ δ in 𝓝[>] (0:ℝ),
    volume.real (Metric.thickening δ (frontier (normLeOne K))) ≤ C*δ) (J : (Ideal (𝓞 K))⁰) :
    ∃ c : ℝ, (fun s : ℝ =>
      (Nat.card {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤ s} : ℝ) -
        c*s) =O[atTop] (fun s => s ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹)) := by
  let L := idealLattice K (FractionalIdeal.mk0 K J)
  have hX : ∀ ⦃x : mixedSpace K⦄ ⦃r : ℝ⦄, x ∈ fundamentalCone K → 0 < r →
      r • x ∈ fundamentalCone K :=
    fun _ _ hx hr => (smul_mem_iff_mem hr.ne').mpr hx
  have hF : ∀ x : mixedSpace K, ∀ ⦃r : ℝ⦄, 0 ≤ r →
      mixedEmbedding.norm (r • x) = r ^ Module.finrank ℝ (mixedSpace K) * mixedEmbedding.norm x := by
    intro x r hr
    rw [mixedEmbedding.norm_smul,mixedEmbedding.finrank,abs_of_nonneg hr]
  have hh := cone_count volume L hX hF (isBounded_normLeOne K) (measurableSet_normLeOne K) h
  rw [mixedEmbedding.finrank] at hh
  refine ⟨volume.real (normLeOne K) / ZLattice.covolume L volume,hh.congr ?_ (fun _ => rfl)⟩
  intro s
  exact congrArg (fun n : ℕ => (n:ℝ) - volume.real (normLeOne K) / ZLattice.covolume L volume * s)
    (Nat.card_congr (idealSetEquiv K J s))

end TaylorGalois.Marks
