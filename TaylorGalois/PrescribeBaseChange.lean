import TaylorGalois.PrescribeMain
import TaylorGalois.FrequencyBaseChange

/-!
# Number field base change for the prescribed series

The permutation group over F is the image of automorphisms of the
common algebraic closure fixing F. The argument applies to every F in
that closure, without requiring it to be normal.
-/

noncomputable section
namespace TaylorGalois.Prescription
open Polynomial Equiv Filter Finset Specialization

attribute [local instance 10] DivisionRing.toRatAlgebra
local instance (priority := high) : Algebra ℚ Qbar := DivisionRing.toRatAlgebra

/-- The pairs to which the joint disjointness assertion applies. -/
abbrev SegmentIndex := {i : ℕ × ℕ // i.1+2 ≤ i.2}

def fields (a : ℕ → ℚ) (i : SegmentIndex) : IntermediateField ℚ Qbar := K a i.val

scoped instance fields_finite (a : ℕ → ℚ) (i : SegmentIndex) :
    FiniteDimensional ℚ (fields a i) := by
  exact @IsSplittingField.finiteDimensional ℚ (fields a i) _ _ _ (block a i.val)
    (rootField_splitting _)

scoped instance fields_galois (a : ℕ → ℚ) (i : SegmentIndex) :
    IsGalois ℚ (fields a i) := by
  let : IsSplittingField ℚ (fields a i) (block a i.val) := rootField_splitting _
  let : Normal ℚ (fields a i) := Normal.of_isSplittingField (block a i.val)
  exact ⟨⟩

variable {a : ℕ → ℚ} {B : Set ℕ} {ε : ℕ → ℝ}

theorem GaloisRealization.joint (h : GaloisRealization B ε a) :
    Frequency.Joint (fields a) := by
  intro I
  have he := h.jointly_disjoint (I.image Subtype.val) (by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact j.property)
  rw [Finset.prod_image Subtype.val_injective.injOn,iSup_finset_image] at he
  exact he

/-- The permutation image on the roots over a subfield of the closure. -/
def groupOver (F : IntermediateField ℚ Qbar) (P : ℚ[X]) :
    Subgroup (Perm (P.rootSet Qbar)) :=
  F.fixingSubgroup.map ((Gal.galActionHom P Qbar).comp (Gal.restrict P Qbar))

theorem groupOver_eq (F : IntermediateField ℚ Qbar) (i : SegmentIndex)
    (he : Frequency.over F (fields a i) = ⊤) :
    groupOver F (block a i.val) = (Gal.galActionHom (block a i.val) Qbar).range := by
  let L := fields a i
  let P := block a i.val
  apply le_antisymm
  · rintro _ ⟨φ,_,rfl⟩
    exact ⟨Gal.restrict P Qbar φ,rfl⟩
  rintro _ ⟨σ,rfl⟩
  obtain ⟨φ,rfl⟩ := Gal.restrict_surjective P Qbar σ
  have hmem : φ.restrictNormal L ∈ Frequency.over F L := by rw [he];trivial
  obtain ⟨ψ,hψ,hp⟩ := Subgroup.mem_map.mp hmem
  refine ⟨ψ,hψ,?_⟩
  change Gal.galActionHom P Qbar (Gal.restrict P Qbar ψ) =
    Gal.galActionHom P Qbar (Gal.restrict P Qbar φ)
  apply Perm.ext
  intro z
  apply Subtype.ext
  rw [Gal.galActionHom_restrict,Gal.galActionHom_restrict]
  let t : L := ⟨z,IntermediateField.subset_adjoin ℚ (P.rootSet Qbar) z.property⟩
  change ψ (algebraMap L Qbar t) = φ (algebraMap L Qbar t)
  change ψ.restrictNormal L = φ.restrictNormal L at hp
  rw [← AlgEquiv.restrictNormal_commutes,← AlgEquiv.restrictNormal_commutes,hp]

def affected (a : ℕ → ℚ) (F : IntermediateField ℚ Qbar) : Set SegmentIndex :=
  {i | groupOver F (block a i.val) ≠ (Gal.galActionHom (block a i.val) Qbar).range}

/-- The base-change bound, directly on the actual permutation images. -/
theorem GaloisRealization.base_change (h : GaloisRealization B ε a)
    (F : IntermediateField ℚ Qbar) [FiniteDimensional ℚ F] :
    (affected a F).Finite ∧ (affected a F).ncard ≤ Nat.log 2 (Module.finrank ℚ F) := by
  obtain ⟨hf,hc⟩ := h.joint.changed F
  have hsub : affected a F ⊆ {i | Frequency.over F (fields a i) ≠ ⊤} :=
    fun i hi he => hi (groupOver_eq F i he)
  exact ⟨hf.subset hsub,(Set.ncard_le_ncard hsub hf).trans hc⟩

theorem GaloisRealization.eventually_same (h : GaloisRealization B ε a)
    (F : IntermediateField ℚ Qbar) [FiniteDimensional ℚ F] :
    ∀ᶠ n in atTop, groupOver F (trunc a n) = (Gal.galActionHom (trunc a n) Qbar).range := by
  let e : ℕ ↪ SegmentIndex := ⟨fun n => ⟨(0,n+2),by simp⟩,by
    intro m n hmn
    have : m+2 = n+2 := congrArg (fun i : SegmentIndex => i.val.2) hmn
    omega⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.joint.eventually_eq_top F e)
  filter_upwards [eventually_ge_atTop (N+2)] with n hn
  have he := groupOver_eq F (e (n-2)) (hN (n-2) (by omega))
  change groupOver F (trunc a (n-2+2)) = (Gal.galActionHom (trunc a (n-2+2)) Qbar).range at he
  rwa [Nat.sub_add_cancel (by omega : 2 ≤ n)] at he

end TaylorGalois.Prescription
