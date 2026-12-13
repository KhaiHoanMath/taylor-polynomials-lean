import TaylorGalois.TailPrimeOrbitGeneral
import TaylorGalois.TailInvariantBlocks
import TaylorGalois.TailMinkowskiSurplus

/-!
# An additive-discriminant criterion using an invariant inertia fiber

A long inertia orbit and a coprime invariant fiber bound every proper
normal block. The actual field discriminant controls the number of
blocks even with a bounded additive error in its valuation.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Tail
open NumberField Polynomial IntermediateField MulAction Equiv
open scoped Classical Pointwise

def RootFieldDiscrBound (q : ℚ[X]) (p C : ℕ) : Prop :=
  let L := q.SplittingField
  letI : NumberField L := NumberField.of_module_finite ℚ L
  ∀ β : q.rootSet L, padicValNat p (NumberField.discr ℚ⟮(β : L)⟯).natAbs ≤
    Module.finrank ℚ ℚ⟮(β : L)⟯+C

def InertiaInvariantFiber (q : ℚ[X]) (p s : ℕ) : Prop :=
  let L := q.SplittingField
  letI : NumberField L := NumberField.of_module_finite ℚ L
  ∀ J : Ideal (𝓞 L), J.IsPrime → (p : 𝓞 L) ∈ J →
    ∃ S : Set (q.rootSet L), IsFixedBlock (J.inertia Gal(L/ℚ)) S ∧ S.ncard=s

theorem symmetric_of_prime_three_surplus {f : ℤ[X]} {m c s C : ℕ}
    (hf : Irreducible (ThreeTerm.overQ f))
    (hv : RootFieldDiscrBound (ThreeTerm.overQ f) 3 C)
    (hs : InertiaSwapsAway (ThreeTerm.overQ f) 3)
    (ho : InertiaOrbitLength (ThreeTerm.overQ f) 3 m)
    (hS : InertiaInvariantFiber (ThreeTerm.overQ f) 3 s)
    (hmc : m+c = (ThreeTerm.overQ f).natDegree) (hcop : m.Coprime s)
    (hn : (63+3*C)*c < (ThreeTerm.overQ f).natDegree) :
    Means.symmetric (ThreeTerm.overQ f) := by
  let q := ThreeTerm.overQ f
  let L := q.SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  let : Normal ℚ L := SplittingField.instNormal q
  let : IsGalois ℚ L := ⟨⟩
  let : Fact ((q.map (algebraMap ℚ L)).Splits) := ⟨SplittingField.splits q⟩
  obtain ⟨β,J,hJ,hpJ,hcount⟩ := ho
  let : J.IsPrime := hJ
  obtain ⟨T,hT,hTcard⟩ := hS J hJ hpJ
  let S := inertiaAway L 3
  let H := Subgroup.normalClosure S
  let E := orbitField H (β : L)
  let K := ℚ⟮(β : L)⟯
  have hEK : E ≤ K := orbitField_le_root H β
  let : Algebra E K := (IntermediateField.inclusion hEK).toAlgebra
  have hpow : ∃ e : ℕ, (NumberField.discr E).natAbs = 3^e := by
    apply orbitField_discr_prime_power
    intro p hp hp3 P hP hpP σ hσ
    exact Subgroup.subset_normalClosure ⟨p,hp,hp3,P,hP,hpP,hσ⟩
  have hEbound : Module.finrank ℚ E ≤ 63+3*C :=
    subfield_degree_bound_of_three_additive_discr (K := K) E hpow (hv β)
  have hcard : Nat.card (q.rootSet L) = q.natDegree := by
    rw [Nat.card_eq_fintype_card]
    exact card_rootSet_eq_natDegree hf.separable (SplittingField.splits q)
  let : IsPretransitive Gal(L/ℚ) (q.rootSet L) := by
    constructor
    intro x y
    have hx := minpoly.eq_of_irreducible hf (mem_rootSet.mp x.property).2
    have hy := minpoly.eq_of_irreducible hf (mem_rootSet.mp y.property).2
    obtain ⟨g,hg⟩ := (Normal.minpoly_eq_iff_mem_orbit L).mp (hy.symm.trans hx)
    exact ⟨g,Subtype.ext hg⟩
  have hdegree : Module.finrank ℚ E*(orbit H β).ncard = q.natDegree := by
    rw [root_orbit_card_eq]
    exact orbitField_degree_of_root hf H β
  have hfull : orbit H β = Set.univ := by
    by_contra hproper
    have hsmall := proper_block_le_complement_of_coprime_fixed
      (IsBlock.orbit_of_normal β) (J.inertia Gal(L/ℚ)) (mem_orbit_self β) hT
      (by rwa [hcount,hTcard]) hproper
    have hcomp : (orbit (J.inertia Gal(L/ℚ)) β)ᶜ.ncard = c := by
      have ht := Set.ncard_add_ncard_compl (orbit (J.inertia Gal(L/ℚ)) β)
      rw [hcard,hcount] at ht
      exact Nat.add_left_cancel (ht.trans hmc.symm)
    rw [hcomp] at hsmall
    have hle : q.natDegree ≤ (63+3*C)*c := by
      rw [← hdegree]
      exact Nat.mul_le_mul hEbound hsmall
    exact hn.not_ge hle
  have hE : Module.finrank ℚ E = 1 := by
    rw [hfull,Set.ncard_univ,hcard] at hdegree
    exact Nat.eq_of_mul_eq_mul_right hf.natDegree_pos (by simpa using hdegree)
  exact symmetric_label_of_orbitField_degree_one hf β S hs hE

end TaylorGalois.Tail
