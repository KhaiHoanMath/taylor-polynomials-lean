import TaylorGalois.TailTrinomialSymmetric
import TaylorGalois.TailDyadicObstruction

/-!
# A symmetric-group criterion at the discriminant boundary

The nonstrict two-adic discriminant bound is sufficient if one
dyadic inertia group fixes one root. Its prime has ramification index
one in the orbit field, excluding the imaginary quadratic exception
by the ideal-square obstruction.
-/

noncomputable section
namespace TaylorGalois.Tail

open NumberField Polynomial IntermediateField MulAction Equiv
open scoped Classical

/-- One root is fixed by the inertia group of one prime above two
in the splitting field. A simple root modulo two supplies this data. -/
def DyadicFixedRoot (q : ℚ[X]) : Prop :=
  letI : NumberField q.SplittingField := NumberField.of_module_finite ℚ _
  ∃ β : q.rootSet q.SplittingField, ∃ J : Ideal (𝓞 q.SplittingField),
    J.IsPrime ∧ (2 : 𝓞 q.SplittingField) ∈ J ∧
      ∀ σ ∈ J.inertia Gal(q.SplittingField/ℚ), σ (β : q.SplittingField) = β

private theorem closure_swap_dyadic {α : Type*} [Fintype α] [DecidableEq α]
    {σ τ : Perm α} (hσ : σ.IsSwap) (hτ : τ ∈ Subgroup.closure {σ}) :
    τ = 1 ∨ τ.IsSwap := by
  rw [← Subgroup.zpowers_eq_closure] at hτ
  have h := mem_zpowers_iff_mem_range_orderOf.mp hτ
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
  have hi2 : i < 2 := by simpa only [Finset.mem_range, hσ.orderOf] using hi
  interval_cases i <;> simp_all

variable {f : ℤ[X]}

set_option backward.isDefEq.respectTransparency false in
/-- The trinomial inertia criterion with the nonstrict discriminant
bound, provided that a dyadic inertia group fixes a root. -/
theorem symmetric_of_trinomial_discr_le
    (hm : f.Monic) (hf : Irreducible (ThreeTerm.overQ f))
    {A s : ℕ} (hs : 0 < s) (hA : s < A) (hc : A.Coprime s)
    {a b : ℤ} (hd : f ∣ X^A + C a * X^s + C b)
    (hab : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ b)
    (hv : padicValRat 2 (ThreeTerm.overQ f).discr ≤ (ThreeTerm.overQ f).natDegree)
    (hdyadic : DyadicFixedRoot (ThreeTerm.overQ f)) :
    Means.symmetric (ThreeTerm.overQ f) := by
  let q := ThreeTerm.overQ f
  let L := q.SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  let : Normal ℚ L := SplittingField.instNormal q
  let : IsGalois ℚ L := ⟨⟩
  let : Fact ((q.map (algebraMap ℚ L)).Splits) := ⟨SplittingField.splits q⟩
  obtain ⟨β,J,hJ,h2J,hfix⟩ := hdyadic
  let : J.IsPrime := hJ
  let S := oddInertia L
  let H := Subgroup.normalClosure S
  let E := orbitField H (β : L)
  let K := ℚ⟮(β : L)⟯
  have hEK : E ≤ K := orbitField_le_root H β
  let : Algebra E K := (IntermediateField.inclusion hEK).toAlgebra
  have hpow : ∃ e : ℕ, (NumberField.discr E).natAbs = 2^e := by
    apply orbitField_discr_two_power
    intro p hp hp2 I hI hpI σ hσ
    exact Subgroup.subset_normalClosure ⟨p,hp,hp2,I,hI,hpI,hσ⟩
  let pb : PowerBasis ℚ K := IntermediateField.adjoin.powerBasis (IsIntegral.of_finite ℚ (β : L))
  have hmin : minpoly ℚ pb.gen = q := by
    rw [show pb = IntermediateField.adjoin.powerBasis
      (IsIntegral.of_finite ℚ (β : L)) from rfl,
      IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen]
    have h := minpoly.eq_of_irreducible hf (mem_rootSet.mp β.property).2
    simpa only [(hm.map (algebraMap ℤ ℚ)).leadingCoeff, inv_one, C_1, mul_one] using h.symm
  have hInt : IsIntegral ℤ pb.gen := by
    apply (isIntegral_algebraMap_iff (algebraMap K L).injective).mp
    exact (ThreeTerm.integralRoot hm β).property
  have hKdeg : Module.finrank ℚ K = q.natDegree := by
    rw [pb.finrank, ← pb.natDegree_minpoly, hmin]
  have hKfix : K ≤ fixedField (J.inertia Gal(L/ℚ)) := by
    rw [adjoin_simple_le_iff, mem_fixedField_iff]
    exact hfix
  have hEfix : ∀ σ ∈ J.inertia Gal(L/ℚ), ∀ x : E, σ (x : L) = x := by
    intro σ hσ x
    exact (mem_fixedField_iff _ _).mp (hKfix (hEK x.property)) σ hσ
  let P := J.under (𝓞 E)
  have h2P : (2 : 𝓞 E) ∈ P := by
    change (2 : 𝓞 E) ∈ J.under (𝓞 E)
    rw [Ideal.mem_under, map_ofNat]
    exact h2J
  have hu : P.ramificationIdx ℤ = 1 :=
    ramificationIdx_eq_one_of_inertia_fixes E Nat.prime_two J h2J hEfix
  have hE : Module.finrank ℚ E = 1 := by
    apply subfield_degree_one_of_discr_le_of_unramified E pb hInt hpow _ P h2P hu
    rwa [hmin,hKdeg]
  apply symmetric_label_of_orbitField_degree_one hf β S _ hE
  intro σ hσ
  obtain ⟨p,hp,hp2,I,hI,hpI,hi⟩ := hσ
  have hI0 : I ≠ ⊥ := fun he =>
    (Nat.cast_ne_zero.mpr hp.ne_zero) (Ideal.mem_bot.mp (he ▸ hpI))
  have : I.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hI0 hI
  have hg : Transfer.act q L σ ∈ ThreeTerm.inertiaImage f I := ⟨σ,hi,rfl⟩
  have he : Transfer.act q L σ = toPermHom Gal(L/ℚ) (q.rootSet L) σ :=
    Equiv.ext fun x => Subtype.ext (Gal.galActionHom_restrict q L σ x)
  obtain htr | ⟨τ,hτ,htr⟩ := ThreeTerm.inertia hm hf.separable hs hA hc hd I hp hpI
    (hab p hp hp2).1 (hab p hp hp2).2
  · rw [htr, Subgroup.mem_bot, he] at hg
    exact Or.inl hg
  · rw [htr] at hg
    simpa only [he] using closure_swap_dyadic hτ hg

end TaylorGalois.Tail
