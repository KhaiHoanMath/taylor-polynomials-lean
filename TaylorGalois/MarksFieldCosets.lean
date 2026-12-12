import TaylorGalois.MarksFieldReduction
import Mathlib.FieldTheory.Galois.Basic

/-!
# Reductions of embeddings of fixed fields

Left cosets label distinct embeddings of the ring of integers of the
fixed field. For all sufficiently large residue characteristics the
labels still give distinct reductions, uniformly in the reduction map.
-/

noncomputable section
namespace TaylorGalois.Marks
open NumberField IsDedekindDomain Filter IntermediateField

variable {K : Type} [Field K] [NumberField K]
variable (H : Subgroup Gal(K/ℚ))

/-- Restrict a Galois automorphism to the integers in the fixed field. -/
def conjugate (g : Gal(K/ℚ)) : 𝓞 (fixedField H) →+* 𝓞 K :=
  (MulSemiringAction.toRingHom _ _ g).comp (algebraMap (𝓞 (fixedField H)) (𝓞 K))

theorem conjugate_apply (g : Gal(K/ℚ)) (x : 𝓞 (fixedField H)) :
    conjugate H g x = g • (algebraMap (𝓞 (fixedField H)) (𝓞 K) x) := rfl

theorem conjugate_coe (g : Gal(K/ℚ)) (x : 𝓞 (fixedField H)) :
    algebraMap (𝓞 K) K (conjugate H g x) =
      g (algebraMap (fixedField H) K (algebraMap (𝓞 (fixedField H)) (fixedField H) x)) := by
  rfl

theorem conjugate_eq (g h : Gal(K/ℚ)) :
    conjugate H g = conjugate H h ↔ (g : Gal(K/ℚ) ⧸ H) = ↑h := by
  rw [QuotientGroup.eq]
  have e : g⁻¹ * h ∈ H ↔ ∀ x : fixedField H, g x = h x := by
    have hf := fixingSubgroup_fixedField H
    rw [← hf,IntermediateField.mem_fixingSubgroup_iff,hf]
    constructor
    · intro hs x
      have ht := hs x x.property
      change g.symm (h x) = x.val at ht
      exact (g.symm_apply_eq.mp ht).symm
    · intro hs x hx
      change g.symm (h x) = x
      exact g.symm_apply_eq.mpr (hs ⟨x,hx⟩).symm
  rw [e]
  constructor
  · intro he x
    let f (s : Gal(K/ℚ)) := s.toRingHom.comp (algebraMap (fixedField H) K)
    have hf : f g = f h := by
      apply IsFractionRing.ringHom_ext (A := 𝓞 (fixedField H))
      intro y
      exact (conjugate_coe H g y).symm.trans (by rw [he,conjugate_coe];rfl)
    exact DFunLike.congr_fun hf x
  · intro he
    apply RingHom.ext
    intro x
    apply RingOfIntegers.coe_injective
    rw [conjugate_coe,conjugate_coe]
    exact he _

def embedding (q : Gal(K/ℚ) ⧸ H) : 𝓞 (fixedField H) →+* 𝓞 K :=
  conjugate H (Classical.choose (QuotientGroup.mk_surjective q))

@[simp] theorem embedding_mk (g : Gal(K/ℚ)) : embedding H ↑g = conjugate H g :=
  (conjugate_eq H _ _).mpr (Classical.choose_spec (QuotientGroup.mk_surjective _))

theorem embedding_smul (g : Gal(K/ℚ)) (q : Gal(K/ℚ) ⧸ H) (x : 𝓞 (fixedField H)) :
    embedding H (g • q) x = g • embedding H q x := by
  obtain ⟨s,rfl⟩ := QuotientGroup.mk_surjective q
  change embedding H ↑(g*s) x = _
  rw [embedding_mk,embedding_mk,conjugate_apply,conjugate_apply,mul_smul]

theorem embedding_injective : Function.Injective (embedding H) := by
  intro q r e
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective r
  rw [embedding_mk,embedding_mk] at e
  exact (conjugate_eq H _ _).mp e

variable {k : Type} [Field k]

def reduceEmbedding (ρ : 𝓞 K →+* k) (q : Gal(K/ℚ) ⧸ H) : 𝓞 (fixedField H) →+* k :=
  ρ.comp (embedding H q)

theorem eventually_injective :
    ∀ᶠ p : ℕ in atTop, ∀ (k : Type) [Field k] [CharP k p] (ρ : 𝓞 K →+* k),
      Function.Injective (reduceEmbedding H ρ) := by
  have hs (q r : Gal(K/ℚ) ⧸ H) :
      ∀ᶠ p : ℕ in atTop, ∀ (k : Type) [Field k] [CharP k p] (ρ : 𝓞 K →+* k),
        reduceEmbedding H ρ q = reduceEmbedding H ρ r → q = r := by
    by_cases h : q = r
    · exact Eventually.of_forall (fun _ _ _ _ _ _ => h)
    have hd := (embedding_injective H).ne h
    obtain ⟨x,hx⟩ := DFunLike.ne_iff.mp hd
    filter_upwards [reduction_separates hx] with p hp k _ _ ρ he
    exact (hp k ρ (DFunLike.congr_fun he x)).elim
  filter_upwards [eventually_all.mpr fun q => eventually_all.mpr (hs q)] with p hp k _ _ ρ
  exact fun q r => hp q r k ρ

end TaylorGalois.Marks
