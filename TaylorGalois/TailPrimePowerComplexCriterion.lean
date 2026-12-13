import TaylorGalois.TailPrimeThreeSurplusCriterion
import TaylorGalois.TailPrimePowerTower
import TaylorGalois.TailOrbitTotallyComplex

/-!
# The totally-complex orbit-field criterion

The long odd inertia orbit makes the small normal-block degree odd.
Total complexity then descends to the orbit field. A supplied numerical
discriminant theorem is applied only to this proved signature.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Tail
open NumberField Polynomial IntermediateField MulAction Equiv Module
open scoped Classical Pointwise

def RootFieldScaledDiscrBound (q : ℚ[X]) (p e C : ℕ) : Prop :=
  let L := q.SplittingField
  letI : NumberField L := NumberField.of_module_finite ℚ L
  ∀ β : q.rootSet L, padicValNat p (NumberField.discr ℚ⟮(β : L)⟯).natAbs ≤
    e*finrank ℚ ℚ⟮(β : L)⟯+C

def RootFieldsTotallyComplex (q : ℚ[X]) : Prop :=
  let L := q.SplittingField
  letI : NumberField L := NumberField.of_module_finite ℚ L
  ∀ β : q.rootSet L, IsTotallyComplex ℚ⟮(β : L)⟯

def ComplexDiscriminantDegreeBound (C B : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K],
    (NumberField.discr K).natAbs≤21^(finrank ℚ K+C) → finrank ℚ K≤B

theorem symmetric_of_prime_power_complex_bound {f : ℤ[X]} {p e m c s C B : ℕ}
    (hp : p.Prime) (hpB : p≤21) (hpeB : p^e≤21)
    (hf : Irreducible (ThreeTerm.overQ f))
    (hv : RootFieldScaledDiscrBound (ThreeTerm.overQ f) p e C)
    (htc : RootFieldsTotallyComplex (ThreeTerm.overQ f))
    (hs : InertiaSwapsAway (ThreeTerm.overQ f) p)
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
  let S := inertiaAway L p
  let H := Subgroup.normalClosure S
  let E := orbitField H (β : L)
  let K := ℚ⟮(β : L)⟯
  let : IsTotallyComplex K := htc β
  have hEK : E≤K := orbitField_le_root H β
  let : Algebra E K := (IntermediateField.inclusion hEK).toAlgebra
  have hpow : ∃ a : ℕ, (NumberField.discr E).natAbs=p^a := by
    apply orbitField_discr_prime_power
    intro r hr hrp P hP hrP σ hσ
    exact Subgroup.subset_normalClosure ⟨r,hr,hrp,P,hP,hrP,hσ⟩
  have hdisc : (NumberField.discr E).natAbs≤21^(finrank ℚ E+C) :=
    subfield_prime_power_absolute_bound (K := K) E p hpow (hv β) hpB hpeB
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
