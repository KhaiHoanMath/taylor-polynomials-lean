import TaylorGalois.AbsoluteAction
import TaylorGalois.NormalPlaces

/-!
# Symmetric Galois groups after extension of scalars

Over a normal extension the new image is a normal subgroup of the old
one. A nonsquare discriminant supplies an odd permutation. In particular
a full symmetric group survives over any field whose normal closure
leaves the discriminant nonsquare. This includes degrees two to four.
-/

open Polynomial Equiv Equiv.Perm
open scoped Classical

namespace TaylorGalois.Transfer
open Central

variable {k : Type*} [Field k] (f : k[X])

theorem symmetric_iff (hs : f.Separable) :
    image f = ⊤ ↔ Nat.card f.Gal = f.natDegree.factorial := by
  have he : Nat.card (f.rootSet f.SplittingField) = f.natDegree := by
    rw [Nat.card_eq_fintype_card]
    exact card_rootSet_eq_natDegree hs (SplittingField.splits f)
  rw [← Subgroup.card_eq_iff_eq_top, card_image, Nat.card_perm, he]

variable (L : Type*) [Field L] [Algebra k L]

theorem symmetric_descend [Algebra.IsAlgebraic k L] (hs : f.Separable)
    (ht : image (f.map (algebraMap k L)) = ⊤) : image f = ⊤ := by
  apply Subgroup.eq_top_of_card_eq
  refine le_antisymm (Subgroup.card_le_card_group _) ?_
  have he : Nat.card (f.rootSet f.SplittingField) = f.natDegree := by
    rw [Nat.card_eq_fintype_card]
    exact card_rootSet_eq_natDegree hs (SplittingField.splits f)
  rw [card_image, Nat.card_perm, he]
  have hu := (symmetric_iff _ hs.map).mp ht
  rw [natDegree_map] at hu
  rw [← hu]
  exact card_le f L

/-- On the common root set, the sign is the sign of the Galois
representation over the extended coefficient field. -/
private theorem over_odd (Ω : Type*) [Field Ω] [Algebra k Ω] [Algebra L Ω]
    [IsScalarTower k L Ω] [Fact ((f.map (algebraMap k Ω)).Splits)]
    [Normal L Ω] [CharZero L] (hs : f.Separable) (hd : 0 < f.natDegree)
    (hn : ¬ IsSquare (f.map (algebraMap k L)).discr) :
    ∃ σ ∈ (over f Ω L).range, sign σ = -1 := by
  let g := f.map (algebraMap k L)
  have he : g.map (algebraMap L Ω) = f.map (algebraMap k Ω) := by
    unfold g
    rw [map_map, ← IsScalarTower.algebraMap_eq]
  let : Fact ((g.map (algebraMap L Ω)).Splits) := ⟨he.symm ▸ Fact.out⟩
  have hr : g.rootSet Ω = f.rootSet Ω := by
    simp only [rootSet, aroots_def, he]
  let e := Equiv.setCongr hr
  by_contra! h
  apply hn
  apply (Sign.square_discr_iff_gal_le_alternating_of_splits (E := Ω)
    g hs.map (by unfold g; rwa [natDegree_map])).mpr
  rintro _ ⟨τ,rfl⟩
  obtain ⟨σ,rfl⟩ := Gal.restrict_surjective g Ω τ
  have hact : e.permCongr (Gal.galActionHom g Ω (Gal.restrict g Ω σ)) =
      over f Ω L σ := by
    apply Perm.ext
    intro x
    rw [permCongr_apply]
    apply Subtype.ext
    exact (Gal.galActionHom_restrict g Ω σ (e.symm x)).trans
      (Gal.galActionHom_restrict f Ω (σ.restrictScalars k) x).symm
  rw [mem_alternatingGroup, ← sign_permCongr e, hact]
  exact (Int.units_eq_one_or _).resolve_right (h _ ⟨σ,rfl⟩)

theorem symmetric_normal [Normal k L] [CharZero L] (hs : f.Separable)
    (hd : 0 < f.natDegree) (ht : image f = ⊤)
    (hn : ¬ IsSquare (f.map (algebraMap k L)).discr) :
    image (f.map (algebraMap k L)) = ⊤ := by
  let Ω := AlgebraicClosure L
  have : IsAlgClosure k Ω := ⟨inferInstance, Algebra.IsAlgebraic.trans k L Ω⟩
  let : Fact ((f.map (algebraMap k Ω)).Splits) := ⟨IsAlgClosed.splits _⟩
  have he : Nat.card (f.rootSet Ω) = f.natDegree := by
    rw [Nat.card_eq_fintype_card]
    exact card_rootSet_eq_natDegree hs Fact.out
  have ha : (act f Ω).range = ⊤ := by
    rw [← Subgroup.card_eq_iff_eq_top, card_act, Nat.card_perm, he]
    exact (symmetric_iff f hs).mp ht
  have : (over f Ω L).range.Normal :=
    ⟨fun σ hσ τ => stable f Ω L τ (by rw [ha]; exact Subgroup.mem_top _) σ hσ⟩
  obtain ⟨σ,hσ,hodd⟩ := over_odd f L Ω hs hd hn
  have htop := symmetric_of_normal_odd hσ hodd
  rw [symmetric_iff _ hs.map, natDegree_map, ← card_over f Ω L,
    htop, Subgroup.card_top, Nat.card_perm, he]

theorem symmetric_of_normal_extension (M : Type*) [Field M] [Algebra k M] [Algebra L M]
    [IsScalarTower k L M] [Normal k M] [CharZero M] (hs : f.Separable)
    (hd : 0 < f.natDegree) (ht : image f = ⊤)
    (hn : ¬ IsSquare (f.map (algebraMap k M)).discr) :
    image (f.map (algebraMap k L)) = ⊤ := by
  have : Algebra.IsAlgebraic L M := Algebra.IsAlgebraic.tower_top (K := k) L
  apply symmetric_descend _ M hs.map
  rw [map_map, ← IsScalarTower.algebraMap_eq]
  exact symmetric_normal f M hs hd ht hn

end TaylorGalois.Transfer
