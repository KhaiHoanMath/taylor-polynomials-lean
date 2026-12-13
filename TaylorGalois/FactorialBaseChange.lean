import TaylorGalois.AbsoluteAction
import TaylorGalois.NormalPlaces

/-!
# Alternating containment under a nontrivial normal restriction

For a separable polynomial of degree at least five, a nontrivial relative
Galois group over a normal extension suffices to preserve alternating
containment. Inertia can supply the nontriviality without a separate
irreducibility proof over the extension.
-/

noncomputable section
namespace TaylorGalois.Transfer
open Polynomial Central Equiv
open scoped Classical

variable {k : Type*} [Field k] (f : k[X])

/-- Normal scalar extension preserves alternating containment as soon as
the relative root action is nontrivial. -/
theorem ascend_of_nontrivial (L : Type*) [Field L] [Algebra k L]
    [Normal k L] (hs : f.Separable) (hn : 5 ≤ f.natDegree)
    (hcard : 1 < Nat.card (f.map (algebraMap k L)).Gal)
    (ha : alt f ≤ image f) :
    alt (f.map (algebraMap k L)) ≤ image (f.map (algebraMap k L)) := by
  let Ω := AlgebraicClosure L
  have : IsAlgClosure k Ω := ⟨inferInstance, Algebra.IsAlgebraic.trans k L Ω⟩
  let : Fact ((f.map (algebraMap k Ω)).Splits) := ⟨IsAlgClosed.splits _⟩
  have he : Nat.card (f.rootSet Ω) = f.natDegree := by
    rw [Nat.card_eq_fintype_card]
    exact card_rootSet_eq_natDegree hs Fact.out
  have hm := natDegree_map_eq_of_injective (algebraMap k L).injective f
  have hnon : ∃ σ ∈ (over f Ω L).range, σ ≠ 1 := by
    by_contra! h
    have hz : (over f Ω L).range = ⊥ := eq_bot_iff.mpr fun σ hσ =>
      Subgroup.mem_bot.mpr (h σ hσ)
    rw [← card_over f Ω L, hz, Subgroup.card_bot] at hcard
    omega
  obtain ⟨σ,hσ,hne⟩ := hnon
  have hg : alternatingGroup (f.rootSet Ω) ≤ (act f Ω).range := by
    rw [alt_iff_order _ (he.symm ▸ hn), he, card_act]
    exact (alt_iff f hs hn).mp ha
  rw [alt_iff _ hs.map (hm.symm ▸ hn), hm, ← card_over f Ω L, ← he,
    ← alt_iff_order _ (he.symm ▸ hn)]
  exact alternating_of_normalized (he.symm ▸ hn)
    (fun τ h => stable f Ω L τ (hg h)) hσ hne

/-- It is enough to exhibit a nontrivial relative action over a normal
extension containing the new coefficient field. -/
theorem ascent_via_normal_nontrivial (L M : Type*) [Field L] [Field M]
    [Algebra k L] [Algebra k M] [Algebra L M] [IsScalarTower k L M]
    [Normal k M] [Algebra.IsAlgebraic k L]
    (hs : f.Separable) (hn : 5 ≤ f.natDegree)
    (hcard : 1 < Nat.card (f.map (algebraMap k M)).Gal)
    (ha : alt f ≤ image f) :
    alt (f.map (algebraMap k L)) ≤ image (f.map (algebraMap k L)) := by
  have : Algebra.IsAlgebraic L M := Algebra.IsAlgebraic.tower_top (K := k) L
  apply descend _ M hs.map
  · rw [natDegree_map_eq_of_injective (algebraMap k L).injective]
    exact hn
  · rw [map_map, ← IsScalarTower.algebraMap_eq]
    exact ascend_of_nontrivial f M hs hn hcard ha

end TaylorGalois.Transfer
