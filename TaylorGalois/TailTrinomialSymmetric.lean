import TaylorGalois.TailTrinomialInertia
import TaylorGalois.TailInertiaField
import TaylorGalois.TailDiscriminantTower
import TaylorGalois.TailOrbitAction

/-!
# A symmetric-group criterion from the actual trinomial discriminant

For an irreducible monic integral factor of a trinomial, the inertia
groups away from the prime divisors of the two coefficients act as
identities or transpositions. If these coefficients have no odd prime
divisors and the 2-adic discriminant exponent is below the degree,
the orbit field is rational by the discriminant tower and Minkowski.
The conclusion is the full symmetric action on the polynomial roots.
-/

noncomputable section
namespace TaylorGalois.Tail
open NumberField Polynomial IntermediateField MulAction Equiv
open scoped Classical

/-- The set of all elements of inertia above odd rational primes. -/
def oddInertia (L : Type*) [Field L] [NumberField L] : Set Gal(L/ℚ) :=
  {σ | ∃ (p : ℕ), p.Prime ∧ p ≠ 2 ∧ ∃ (J : Ideal (𝓞 L)),
    J.IsPrime ∧ (p : 𝓞 L) ∈ J ∧ σ ∈ J.inertia Gal(L/ℚ)}

private theorem closure_swap {α : Type*} [Fintype α] [DecidableEq α]
    {σ τ : Perm α} (hσ : σ.IsSwap) (hτ : τ ∈ Subgroup.closure {σ}) :
    τ = 1 ∨ τ.IsSwap := by
  rw [← Subgroup.zpowers_eq_closure] at hτ
  have h := mem_zpowers_iff_mem_range_orderOf.mp hτ
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
  have hi2 : i < 2 := by simpa only [Finset.mem_range, hσ.orderOf] using hi
  interval_cases i <;> simp_all

variable {f : ℤ[X]}

set_option backward.isDefEq.respectTransparency false in
/-- An unconditional arithmetic criterion: all assumptions concern
the polynomial, its two trinomial coefficients and its discriminant. -/
theorem symmetric_of_trinomial_discr
    (hm : f.Monic) (hf : Irreducible (ThreeTerm.overQ f))
    {A s : ℕ} (hs : 0 < s) (hA : s < A) (hc : A.Coprime s)
    {a b : ℤ} (hd : f ∣ X^A + C a * X^s + C b)
    (hab : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ b)
    (hv : padicValRat 2 (ThreeTerm.overQ f).discr < (ThreeTerm.overQ f).natDegree) :
    Means.symmetric (ThreeTerm.overQ f) := by
  let q := ThreeTerm.overQ f
  let L := q.SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  let : Normal ℚ L := SplittingField.instNormal q
  let : IsGalois ℚ L := ⟨⟩
  let : Fact ((q.map (algebraMap ℚ L)).Splits) := ⟨SplittingField.splits q⟩
  have hcard := card_rootSet_eq_natDegree (K := L) hf.separable (SplittingField.splits q)
  obtain ⟨β⟩ : Nonempty (q.rootSet L) := Fintype.card_pos_iff.mp (by
    exact hcard.symm ▸ hf.natDegree_pos)
  let S := oddInertia L
  let H := Subgroup.normalClosure S
  let E := orbitField H (β : L)
  let K := ℚ⟮(β : L)⟯
  have hEK : E ≤ K := orbitField_le_root H β
  let : Algebra E K := (IntermediateField.inclusion hEK).toAlgebra
  have hpow : ∃ e : ℕ, (NumberField.discr E).natAbs = 2^e := by
    apply orbitField_discr_two_power
    intro p hp hp2 J hJ hpJ σ hσ
    exact Subgroup.subset_normalClosure ⟨p,hp,hp2,J,hJ,hpJ,hσ⟩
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
  have hE : Module.finrank ℚ E = 1 := by
    apply subfield_degree_one_of_discr_bound E pb hInt hpow
    rwa [hmin,hKdeg]
  apply symmetric_label_of_orbitField_degree_one hf β S _ hE
  intro σ hσ
  obtain ⟨p,hp,hp2,J,hJ,hpJ,hi⟩ := hσ
  have hJ0 : J ≠ ⊥ := fun he =>
    (Nat.cast_ne_zero.mpr hp.ne_zero) (Ideal.mem_bot.mp (he ▸ hpJ))
  have : J.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hJ0 hJ
  have hg : Transfer.act q L σ ∈ ThreeTerm.inertiaImage f J := ⟨σ,hi,rfl⟩
  have he : Transfer.act q L σ = toPermHom Gal(L/ℚ) (q.rootSet L) σ :=
    Equiv.ext fun x => Subtype.ext (Gal.galActionHom_restrict q L σ x)
  obtain htr | ⟨τ,hτ,htr⟩ := ThreeTerm.inertia hm hf.separable hs hA hc hd J hp hpJ
    (hab p hp hp2).1 (hab p hp hp2).2
  · rw [htr, Subgroup.mem_bot, he] at hg
    exact Or.inl hg
  · rw [htr] at hg
    simpa only [he] using closure_swap hτ hg

end TaylorGalois.Tail
