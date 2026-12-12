import TaylorGalois.CentralSmall
import TaylorGalois.PermutationBase
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Comparing Galois groups on a common root set

For a tower k ⊆ L ⊆ Ω, the automorphisms of Ω over either field act
on the same roots. Equality of kernels identifies the order of the
second image with the order of the Galois group over L.
-/

noncomputable section
namespace TaylorGalois.Transfer
open Polynomial Central Equiv
open scoped Classical

theorem alt_iff_order {α : Type*} [Fintype α] [DecidableEq α]
    (H : Subgroup (Perm α)) (hn : 5 ≤ Nat.card α) :
    alternatingGroup α ≤ H ↔ (Nat.card α).factorial ≤ 2 * Nat.card H := by
  have : Nontrivial α := by
    rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card]
    omega
  rw [← Nat.card_perm]
  constructor
  · intro h
    rw [← two_mul_nat_card_alternatingGroup]
    exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective h))
  · intro h
    rw [← Subgroup.index_mul_card H] at h
    have hi := Nat.le_of_mul_le_mul_right h (Nat.card_pos (α := H))
    exact (alternating_restriction_iff hn (le_top (a := H))
      (by rw [Subgroup.relIndex_top_right]; omega)).mpr le_top

variable {k : Type*} [Field k] (f : k[X])

theorem alt_iff (hs : f.Separable) (hn : 5 ≤ f.natDegree) :
    alt f ≤ image f ↔ f.natDegree.factorial ≤ 2 * Nat.card f.Gal := by
  have he : Nat.card (f.rootSet f.SplittingField) = f.natDegree := by
    rw [Nat.card_eq_fintype_card]
    exact card_rootSet_eq_natDegree hs (SplittingField.splits f)
  rw [alt, alt_iff_order _ (he.symm ▸ hn), he, card_image]

variable (Ω : Type*) [Field Ω] [Algebra k Ω] [Fact ((f.map (algebraMap k Ω)).Splits)]

def act := (Gal.galActionHom f Ω).comp (Gal.restrict f Ω)


theorem ker_iff (σ : Gal(Ω/k)) :
    σ ∈ (act f Ω).ker ↔ ∀ x ∈ f.rootSet Ω, σ x = x := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h x hx
    rw [← show ((act f Ω σ) ⟨x,hx⟩).val = σ x from
      Gal.galActionHom_restrict f Ω σ ⟨x,hx⟩, h]
    rfl
  · intro h
    apply Perm.ext
    intro x
    apply Subtype.ext
    exact (Gal.galActionHom_restrict f Ω σ x).trans (h _ x.prop)

theorem card_act [Normal k Ω] : Nat.card (act f Ω).range = Nat.card f.Gal := by
  have he : (act f Ω).range = (Gal.galActionHom f Ω).range := by
    ext σ
    constructor
    · rintro ⟨τ,rfl⟩
      exact ⟨Gal.restrict f Ω τ,rfl⟩
    · rintro ⟨τ,rfl⟩
      obtain ⟨σ,rfl⟩ := Gal.restrict_surjective f Ω τ
      exact ⟨σ,rfl⟩
  rw [he]
  exact (Nat.card_congr (MonoidHom.ofInjective (Gal.galActionHom_injective f Ω)).toEquiv).symm

variable (L : Type*) [Field L] [Algebra k L] [Algebra L Ω] [IsScalarTower k L Ω]

def over := (act f Ω).comp (AlgEquiv.restrictScalarsHom k (S := L))

theorem card_over [Normal L Ω] :
    Nat.card (over f Ω L).range = Nat.card (f.map (algebraMap k L)).Gal := by
  let g := f.map (algebraMap k L)
  have he : g.map (algebraMap L Ω) = f.map (algebraMap k Ω) := by
    unfold g
    rw [map_map, ← IsScalarTower.algebraMap_eq]
  let : Fact ((g.map (algebraMap L Ω)).Splits) := ⟨he.symm ▸ Fact.out⟩
  have hr : g.rootSet Ω = f.rootSet Ω := by
    simp only [rootSet, aroots_def, he]
  have hk : (over f Ω L).ker = (act g Ω).ker := by
    ext σ
    change (AlgEquiv.restrictScalarsHom k σ) ∈ (act f Ω).ker ↔ _
    rw [ker_iff, ker_iff, hr]
    rfl
  rw [← Subgroup.index_ker, hk, Subgroup.index_ker]
  exact card_act g Ω


theorem stable [Normal k L] (τ : Perm (f.rootSet Ω)) (hτ : τ ∈ (act f Ω).range)
    (σ : Perm (f.rootSet Ω)) (hσ : σ ∈ (over f Ω L).range) :
    τ * σ * τ⁻¹ ∈ (over f Ω L).range := by
  obtain ⟨t,rfl⟩ := hτ
  obtain ⟨s,rfl⟩ := hσ
  let a := t * s.restrictScalars k * t⁻¹
  have hf : ∀ x : L, a (algebraMap L Ω x) = algebraMap L Ω x := by
    intro x
    change t (s (t⁻¹ (algebraMap L Ω x))) = _
    rw [← t⁻¹.restrictNormal_commutes L x, s.commutes, t⁻¹.restrictNormal_commutes]
    exact t.apply_symm_apply _
  let b : Gal(Ω/L) := { a.toRingEquiv with commutes' := hf }
  refine ⟨b, ?_⟩
  change act f Ω (t * s.restrictScalars k * t⁻¹) =
    act f Ω t * act f Ω (s.restrictScalars k) * (act f Ω t)⁻¹
  rw [map_mul, map_mul, map_inv]

theorem normal_ascent [Normal k L] [Normal k Ω] [Normal L Ω]
    (hs : f.Separable) (hn : 5 ≤ f.natDegree)
    (hi : Irreducible (f.map (algebraMap k L))) (ha : alt f ≤ image f) :
    alt (f.map (algebraMap k L)) ≤ image (f.map (algebraMap k L)) := by
  have he : Nat.card (f.rootSet Ω) = f.natDegree := by
    rw [Nat.card_eq_fintype_card]
    exact card_rootSet_eq_natDegree hs Fact.out
  have hm := natDegree_map_eq_of_injective (algebraMap k L).injective f
  have hd := natDegree_dvd_card_image hi hs.map
  rw [hm, card_image, ← card_over f Ω L] at hd
  have hnon : ∃ σ ∈ (over f Ω L).range, σ ≠ 1 := by
    by_contra! h
    have hz : (over f Ω L).range = ⊥ := eq_bot_iff.mpr fun σ hσ =>
      Subgroup.mem_bot.mpr (h σ hσ)
    rw [hz, Subgroup.card_bot, Nat.dvd_one] at hd
    omega
  obtain ⟨σ,hσ,hne⟩ := hnon
  have hg : alternatingGroup (f.rootSet Ω) ≤ (act f Ω).range := by
    rw [alt_iff_order _ (he.symm ▸ hn), he, card_act]
    exact (alt_iff f hs hn).mp ha
  rw [alt_iff _ hs.map (hm.symm ▸ hn), hm, ← card_over f Ω L, ← he, ← alt_iff_order _ (he.symm ▸ hn)]
  exact alternating_of_normalized (he.symm ▸ hn) (fun τ h => stable f Ω L τ (hg h)) hσ hne


/-- Extending algebraic scalars can only decrease the order. -/
theorem card_le [Algebra.IsAlgebraic k L] :
    Nat.card (f.map (algebraMap k L)).Gal ≤ Nat.card f.Gal := by
  let E := AlgebraicClosure L
  have : IsAlgClosure k E := ⟨inferInstance, Algebra.IsAlgebraic.trans k L E⟩
  let : Fact ((f.map (algebraMap k E)).Splits) := ⟨IsAlgClosed.splits _⟩
  rw [← card_act f E, ← card_over f E L]
  have h : (over f E L).range ≤ (act f E).range := by
    rintro _ ⟨σ,rfl⟩
    exact ⟨σ.restrictScalars k,rfl⟩
  exact Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective h)

/-- Descent requires no irreducibility assumption. -/
theorem descend [Algebra.IsAlgebraic k L] (hs : f.Separable) (hn : 5 ≤ f.natDegree)
    (ha : alt (f.map (algebraMap k L)) ≤ image (f.map (algebraMap k L))) :
    alt f ≤ image f := by
  have hm := natDegree_map_eq_of_injective (algebraMap k L).injective f
  rw [alt_iff _ hs.map (hm.symm ▸ hn), hm] at ha
  exact (alt_iff f hs hn).mpr (ha.trans (Nat.mul_le_mul_left _ (card_le f L)))


theorem ascend [Normal k L] (hs : f.Separable) (hn : 5 ≤ f.natDegree)
    (hi : Irreducible (f.map (algebraMap k L))) (ha : alt f ≤ image f) :
    alt (f.map (algebraMap k L)) ≤ image (f.map (algebraMap k L)) := by
  let E := AlgebraicClosure L
  have : IsAlgClosure k E := ⟨inferInstance, Algebra.IsAlgebraic.trans k L E⟩
  let : Fact ((f.map (algebraMap k E)).Splits) := ⟨IsAlgClosed.splits _⟩
  exact normal_ascent f E L hs hn hi ha

/-- It suffices to test irreducibility over any normal algebraic extension
containing the coefficient field. -/
theorem iff_of_normal_extension (M : Type*) [Field M] [Algebra k M] [Algebra L M]
    [IsScalarTower k L M] [Normal k M] [Algebra.IsAlgebraic k L]
    (hs : f.Separable) (hn : 5 ≤ f.natDegree)
    (hi : Irreducible (f.map (algebraMap k M))) :
    alt (f.map (algebraMap k L)) ≤ image (f.map (algebraMap k L)) ↔ alt f ≤ image f := by
  refine ⟨descend f L hs hn, fun ha => ?_⟩
  have : Algebra.IsAlgebraic L M := Algebra.IsAlgebraic.tower_top (K := k) L
  apply descend _ M hs.map
  · rw [natDegree_map_eq_of_injective (algebraMap k L).injective]; exact hn
  · rw [map_map, ← IsScalarTower.algebraMap_eq]
    exact ascend f M hs hn hi ha

end TaylorGalois.Transfer

