import TaylorGalois.TailPrimePowerComplexCriterion
import TaylorGalois.TailTwoPrimeTower

/-! # The totally-complex orbit-field criterion with two exceptional primes -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Tail
open NumberField Polynomial IntermediateField MulAction Equiv Module
open scoped Classical Pointwise

def inertiaAwayTwo (L : Type*) [Field L] [NumberField L] (p r : ℕ) : Set Gal(L/ℚ) :=
  {σ | ∃t : ℕ,t.Prime ∧ t≠p ∧ t≠r ∧ ∃J : Ideal (𝓞 L),
    J.IsPrime ∧ (t : 𝓞 L)∈J ∧ σ∈J.inertia Gal(L/ℚ)}

def InertiaSwapsAwayTwo (q : ℚ[X]) (p r : ℕ) : Prop :=
  let L := q.SplittingField
  letI : NumberField L := NumberField.of_module_finite ℚ L
  ∀σ∈inertiaAwayTwo L p r,
    toPermHom Gal(L/ℚ) (q.rootSet L) σ=1 ∨
      (toPermHom Gal(L/ℚ) (q.rootSet L) σ).IsSwap

theorem symmetric_of_two_prime_complex_bound {f : ℤ[X]} {p r e m c s C B : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpr : p≠r) (hpB : p≤21) (hpeB : p^e*r≤21)
    (hf : Irreducible (ThreeTerm.overQ f))
    (hv : RootFieldScaledDiscrBound (ThreeTerm.overQ f) p e C)
    (hvr : RootFieldDiscrBound (ThreeTerm.overQ f) r 0)
    (htc : RootFieldsTotallyComplex (ThreeTerm.overQ f))
    (hs : InertiaSwapsAwayTwo (ThreeTerm.overQ f) p r)
    (ho : InertiaOrbitLength (ThreeTerm.overQ f) p m)
    (hS : InertiaInvariantFiber (ThreeTerm.overQ f) p s)
    (hmc : m+c=(ThreeTerm.overQ f).natDegree) (hcop : m.Coprime s)
    (hodd : Odd m) (hlong : (c-1)*c<m)
    (hbound : ComplexDiscriminantDegreeBound C B)
    (hn : B*c<(ThreeTerm.overQ f).natDegree) :
    Means.symmetric (ThreeTerm.overQ f) := by
  let q := ThreeTerm.overQ f
  let L := q.SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  let : Normal ℚ L := SplittingField.instNormal q
  let : IsGalois ℚ L := ⟨⟩
  let : Fact ((q.map (algebraMap ℚ L)).Splits) := ⟨SplittingField.splits q⟩
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨β,J,hJ,hpJ,hcount⟩ := ho
  let : J.IsPrime := hJ
  obtain ⟨T,hT,hTcard⟩ := hS J hJ hpJ
  let S := inertiaAwayTwo L p r
  let H := Subgroup.normalClosure S
  let E := orbitField H (β : L)
  let K := ℚ⟮(β : L)⟯
  let : IsTotallyComplex K := htc β
  have hEK : E≤K := orbitField_le_root H β
  let : Algebra E K := (IntermediateField.inclusion hEK).toAlgebra
  have hsupport : ∀t,t.Prime → t≠p → t≠r → ¬(t : ℤ)∣NumberField.discr E := by
    intro t ht htp htr
    apply orbitField_not_dvd_discr H (β : L) ht
    intro P hP htP σ hσ
    exact Subgroup.subset_normalClosure ⟨t,ht,htp,htr,P,hP,htP,hσ⟩
  have hdisc : (NumberField.discr E).natAbs≤21^(finrank ℚ E+C) :=
    subfield_two_prime_absolute_bound (K := K) E hp hr hpr hsupport (hv β)
      (by simpa using hvr β) hpB hpeB
  have hcard : Nat.card (q.rootSet L)=q.natDegree := by
    rw [Nat.card_eq_fintype_card]
    exact card_rootSet_eq_natDegree hf.separable (SplittingField.splits q)
  let : IsPretransitive Gal(L/ℚ) (q.rootSet L) := by
    constructor
    intro x y
    have hx := minpoly.eq_of_irreducible hf (mem_rootSet.mp x.property).2
    have hy := minpoly.eq_of_irreducible hf (mem_rootSet.mp y.property).2
    obtain ⟨g,hg⟩ := (Normal.minpoly_eq_iff_mem_orbit L).mp (hy.symm.trans hx)
    exact ⟨g,Subtype.ext hg⟩
  have hdegree : finrank ℚ E*(orbit H β).ncard=q.natDegree := by
    rw [root_orbit_card_eq]
    exact orbitField_degree_of_root hf H β
  have hcomp : (orbit (J.inertia Gal(L/ℚ)) β)ᶜ.ncard=c := by
    have ht := Set.ncard_add_ncard_compl (orbit (J.inertia Gal(L/ℚ)) β)
    rw [hcard,hcount] at ht
    exact Nat.add_left_cancel (ht.trans hmc.symm)
  have hfull : orbit H β=Set.univ := by
    by_contra hproper
    have hsmall := proper_block_le_complement_of_coprime_fixed
      (IsBlock.orbit_of_normal β) (J.inertia Gal(L/ℚ)) (mem_orbit_self β) hT
      (by rwa [hcount,hTcard]) hproper
    rw [hcomp] at hsmall
    let : IsTotallyComplex E := orbitField_totallyComplex_of_small_block H
      (J.inertia Gal(L/ℚ)) β hsmall hcomp (by rwa [hcount]) (by rwa [hcount])
    have hEbound : finrank ℚ E≤B := hbound E hdisc
    have hle : q.natDegree≤B*c := by
      rw [←hdegree]
      exact Nat.mul_le_mul hEbound hsmall
    exact hn.not_ge hle
  have hE : finrank ℚ E=1 := by
    rw [hfull,Set.ncard_univ,hcard] at hdegree
    exact Nat.eq_of_mul_eq_mul_right hf.natDegree_pos (by simpa using hdegree)
  exact symmetric_label_of_orbitField_degree_one hf β S hs hE

end TaylorGalois.Tail
