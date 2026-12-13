import TaylorGalois.TailOrbit
import TaylorGalois.TwoMeans

/-!
# From the orbit field to the full Galois image

Transitivity of a normal subgroup is detected by the degree of its orbit
field. When the normal generators act as identities or transpositions,
transitivity forces the full symmetric image.
-/

noncomputable section
namespace TaylorGalois.Tail

open Polynomial MulAction IntermediateField Equiv
open scoped Pointwise Classical

section Actions

variable {G X : Type*} [Group G] [MulAction G X] [Finite X] [DecidableEq X]

/-- Identities may occur among the generators, for example at unramified primes. -/
theorem transitive_swaps (S : Set G)
    (hs : ∀ g ∈ S, toPermHom G X g = 1 ∨ (toPermHom G X g).IsSwap)
    (ht : IsPretransitive (Subgroup.closure S) X) :
    (Subgroup.closure S).map (toPermHom G X) = ⊤ := by
  let φ := toPermHom G X
  let T := (φ '' S) \ {1}
  have he : Subgroup.closure T = (Subgroup.closure S).map φ := by
    rw [show T = (φ '' S) \ {1} from rfl, Subgroup.closure_sdiff_one, MonoidHom.map_closure]
  have htr : IsPretransitive ((Subgroup.closure S).map φ) X := by
    constructor
    intro x y
    obtain ⟨g,hg⟩ := exists_smul_eq (Subgroup.closure S) x y
    exact ⟨⟨φ g, ⟨g,g.property,rfl⟩⟩, hg⟩
  rw [← he] at htr
  rw [← he]
  apply closure_of_isSwap_of_isPretransitive
  rintro _ ⟨⟨g,hg,rfl⟩,h1⟩
  exact (hs g hg).resolve_left h1

/-- It is enough to test one representative of each conjugacy class. -/
theorem transitive_normal_swaps (S : Set G)
    (hs : ∀ g ∈ S, toPermHom G X g = 1 ∨ (toPermHom G X g).IsSwap)
    (ht : IsPretransitive (Subgroup.normalClosure S) X) :
    (Subgroup.normalClosure S).map (toPermHom G X) = ⊤ := by
  apply transitive_swaps _ _ ht
  intro g hg
  obtain ⟨a,ha,hc⟩ := Group.mem_conjugatesOfSet_iff.mp hg
  obtain ⟨u,rfl⟩ := isConj_iff.mp hc
  rw [map_mul, map_mul, map_inv]
  rcases hs a ha with he | ⟨x,y,hxy,he⟩
  · left
    simp [he]
  · right
    let σ := toPermHom G X u
    exact ⟨σ x, σ y, σ.injective.ne hxy, by
      rw [he, mul_swap_eq_swap_mul, mul_inv_cancel_right]⟩

end Actions

variable {L : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
    {f : ℚ[X]}

/-- If the orbit field is rational, each root is H-conjugate to β. -/
theorem root_transitive_of_orbitField_eq_bot (hf : Irreducible f)
    (H : Subgroup Gal(L/ℚ)) (β : f.rootSet L) (he : orbitField H (β : L) = ⊥) :
    IsPretransitive H (f.rootSet L) := by
  have ht : stabilizer Gal(L/ℚ) (orbit H (β : L)) = ⊤ := by
    rw [← fixingSubgroup_fixedField (H := stabilizer Gal(L/ℚ) (orbit H (β : L)))]
    change (orbitField H (β : L)).fixingSubgroup = ⊤
    rw [he, fixingSubgroup_bot]
  have hall (x : f.rootSet L) : ∃ h : H, h • β = x := by
    have hb := minpoly.eq_of_irreducible hf (mem_rootSet.mp β.2).2
    have hx := minpoly.eq_of_irreducible hf (mem_rootSet.mp x.2).2
    obtain ⟨g,hg⟩ := (Normal.minpoly_eq_iff_mem_orbit L).mp (hx.symm.trans hb)
    have hstab : g • orbit H (β : L) = orbit H (β : L) := by
      apply mem_stabilizer_iff.mp
      rw [ht]
      exact Subgroup.mem_top _
    have hm : (x : L) ∈ orbit H (β : L) := by
      rw [← hstab, ← hg]
      exact Set.smul_mem_smul_set (mem_orbit_self _)
    obtain ⟨h,hh⟩ := hm
    exact ⟨h,Subtype.ext hh⟩
  constructor
  intro x y
  obtain ⟨a,ha⟩ := hall x
  obtain ⟨b,hb⟩ := hall y
  exact ⟨b*a⁻¹, by rw [← ha, mul_smul, inv_smul_smul, hb]⟩

omit [FiniteDimensional ℚ L] in
/-- The action of field automorphisms on the actual roots agrees with
the permutation representation of the polynomial Galois group. -/
theorem root_image [Fact ((f.map (algebraMap ℚ L)).Splits)] :
    (toPermHom Gal(L/ℚ) (f.rootSet L)).range = (Gal.galActionHom f L).range := by
  have he (g : Gal(L/ℚ)) : Gal.galActionHom f L (Gal.restrict f L g) =
      toPermHom Gal(L/ℚ) (f.rootSet L) g :=
    Equiv.ext fun x => Subtype.ext (Gal.galActionHom_restrict f L g x)
  apply le_antisymm
  · rintro _ ⟨g,rfl⟩
    exact ⟨_,he g⟩
  · rintro _ ⟨σ,rfl⟩
    obtain ⟨g,rfl⟩ := Gal.restrict_surjective f L σ
    exact ⟨g,(he g).symm⟩

/-- The orbit-field criterion with a set S of normal generators. -/
theorem symmetric_of_orbitField_eq_bot [Fact ((f.map (algebraMap ℚ L)).Splits)]
    (hf : Irreducible f) (β : f.rootSet L) (S : Set Gal(L/ℚ))
    (hs : ∀ g ∈ S, toPermHom Gal(L/ℚ) (f.rootSet L) g = 1 ∨
      (toPermHom Gal(L/ℚ) (f.rootSet L) g).IsSwap)
    (he : orbitField (Subgroup.normalClosure S) (β : L) = ⊥) :
    (Gal.galActionHom f L).range = ⊤ := by
  have ht := root_transitive_of_orbitField_eq_bot hf _ β he
  have hi := transitive_normal_swaps S hs ht
  rw [← root_image, eq_top_iff, ← hi]
  exact Subgroup.map_le_range _ _

/-- Specialization to the canonical splitting field, using the label
whose frequency is counted in the paper. -/
theorem symmetric_label_of_orbitField_eq_bot (hf : Irreducible f)
    (β : f.rootSet f.SplittingField) (S : Set Gal(f.SplittingField/ℚ))
    (hs : ∀ g ∈ S, toPermHom Gal(f.SplittingField/ℚ) (f.rootSet f.SplittingField) g = 1 ∨
      (toPermHom Gal(f.SplittingField/ℚ) (f.rootSet f.SplittingField) g).IsSwap)
    (he : orbitField (Subgroup.normalClosure S) (β : f.SplittingField) = ⊥) :
    Means.symmetric f := by
  let : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  let : Normal ℚ f.SplittingField := SplittingField.instNormal f
  let : IsGalois ℚ f.SplittingField := ⟨⟩
  have h := symmetric_of_orbitField_eq_bot (L := f.SplittingField) (f := f) hf β S hs he
  exact ⟨hf.separable, h⟩

/-- Numerical form of the orbit-field criterion, suited to a discriminant
argument which rules out every subfield of degree greater than one. -/
theorem symmetric_label_of_orbitField_degree_one (hf : Irreducible f)
    (β : f.rootSet f.SplittingField) (S : Set Gal(f.SplittingField/ℚ))
    (hs : ∀ g ∈ S, toPermHom Gal(f.SplittingField/ℚ) (f.rootSet f.SplittingField) g = 1 ∨
      (toPermHom Gal(f.SplittingField/ℚ) (f.rootSet f.SplittingField) g).IsSwap)
    (he : Module.finrank ℚ (orbitField (Subgroup.normalClosure S) (β : f.SplittingField)) = 1) :
    Means.symmetric f :=
  symmetric_label_of_orbitField_eq_bot hf β S hs (IntermediateField.finrank_eq_one_iff.mp he)

end TaylorGalois.Tail
