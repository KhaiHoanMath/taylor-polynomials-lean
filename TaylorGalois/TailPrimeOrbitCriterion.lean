import TaylorGalois.TailTrinomialSymmetric
import TaylorGalois.TailRamificationOrbit
import TaylorGalois.TailLargerOrbits

/-!
# A prime-three orbit criterion for the full symmetric group

The discriminant tower and Minkowski bound limit the inertia orbit field
to degree at most five.  A long inertia orbit and one fixed root bound
every proper normal block by the complement of that orbit, giving a
contradiction when the degree exceeds five times that complement.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Tail
open NumberField Polynomial IntermediateField MulAction Equiv
open scoped Classical

/-- All inertia elements outside a specified rational prime. -/
def inertiaAway (L : Type*) [Field L] [NumberField L] (q : ℕ) : Set Gal(L/ℚ) :=
  {σ | ∃ (p : ℕ), p.Prime ∧ p ≠ q ∧ ∃ (J : Ideal (𝓞 L)),
    J.IsPrime ∧ (p : 𝓞 L) ∈ J ∧ σ ∈ J.inertia Gal(L/ℚ)}

/-- The actual inertia permutations away from the exceptional prime are
identities or transpositions. -/
def InertiaSwapsAway (q : ℚ[X]) (p : ℕ) : Prop :=
  let L := q.SplittingField
  letI : NumberField L := NumberField.of_module_finite ℚ L
  ∀ σ ∈ inertiaAway L p,
    toPermHom Gal(L/ℚ) (q.rootSet L) σ = 1 ∨
      (toPermHom Gal(L/ℚ) (q.rootSet L) σ).IsSwap

/-- At a prime over `p`, inertia has an orbit whose complement has size
`c`, and also fixes a root. -/
def FixedInertiaOrbit (q : ℚ[X]) (p c : ℕ) : Prop :=
  let L := q.SplittingField
  letI : NumberField L := NumberField.of_module_finite ℚ L
  ∃ (β z : q.rootSet L) (J : Ideal (𝓞 L)),
    J.IsPrime ∧ (p : 𝓞 L) ∈ J ∧
      (orbit (J.inertia Gal(L/ℚ)) β).ncard + c = q.natDegree ∧
      ∀ σ ∈ J.inertia Gal(L/ℚ), σ (z : L) = z

set_option backward.isDefEq.respectTransparency false in
/-- The prime-three discriminant and orbit criterion has no Galois-group
assumption.  Its inputs are inertia permutations, an actual inertia orbit,
and the discriminant of the given integral polynomial. -/
theorem symmetric_of_prime_three_orbit {f : ℤ[X]} {c : ℕ}
    (hm : f.Monic) (hf : Irreducible (ThreeTerm.overQ f))
    (hv : padicValRat 3 (ThreeTerm.overQ f).discr ≤ (ThreeTerm.overQ f).natDegree)
    (hs : InertiaSwapsAway (ThreeTerm.overQ f) 3)
    (ho : FixedInertiaOrbit (ThreeTerm.overQ f) 3 c)
    (hn : 5*c < (ThreeTerm.overQ f).natDegree) :
    Means.symmetric (ThreeTerm.overQ f) := by
  let q := ThreeTerm.overQ f
  let L := q.SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  let : Normal ℚ L := SplittingField.instNormal q
  let : IsGalois ℚ L := ⟨⟩
  let : Fact ((q.map (algebraMap ℚ L)).Splits) := ⟨SplittingField.splits q⟩
  obtain ⟨β, z, J, hJ, hpJ, hcount, hfix⟩ := ho
  let : J.IsPrime := hJ
  let S := inertiaAway L 3
  let H := Subgroup.normalClosure S
  let E := orbitField H (β : L)
  let K := ℚ⟮(β : L)⟯
  have hEK : E ≤ K := orbitField_le_root H β
  let : Algebra E K := (IntermediateField.inclusion hEK).toAlgebra
  have hpow : ∃ e : ℕ, (NumberField.discr E).natAbs = 3^e := by
    apply orbitField_discr_prime_power
    intro p hp hp3 P hP hpP σ hσ
    exact Subgroup.subset_normalClosure ⟨p, hp, hp3, P, hP, hpP, hσ⟩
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
  have hEbound : Module.finrank ℚ E ≤ 5 := by
    apply subfield_degree_le_five_of_discr_bound E pb hInt hpow
    rwa [hmin, hKdeg]
  have hcard : Nat.card (q.rootSet L) = q.natDegree := by
    rw [Nat.card_eq_fintype_card]
    exact card_rootSet_eq_natDegree hf.separable (SplittingField.splits q)
  let : IsPretransitive Gal(L/ℚ) (q.rootSet L) := by
    constructor
    intro x y
    have hx := minpoly.eq_of_irreducible hf (mem_rootSet.mp x.property).2
    have hy := minpoly.eq_of_irreducible hf (mem_rootSet.mp y.property).2
    obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit L).mp (hy.symm.trans hx)
    exact ⟨g, Subtype.ext hg⟩
  have hdegree : Module.finrank ℚ E * (orbit H β).ncard = q.natDegree := by
    rw [root_orbit_card_eq]
    exact orbitField_degree_of_root hf H β
  have hE : Module.finrank ℚ E = 1 := by
    by_contra he
    have hproper : orbit H β ≠ Set.univ := by
      intro hu
      rw [hu, Set.ncard_univ, hcard] at hdegree
      apply he
      exact Nat.eq_of_mul_eq_mul_right hf.natDegree_pos (by simpa using hdegree)
    have hfix' : ∀ σ : J.inertia Gal(L/ℚ), σ • z = z := by
      intro σ
      apply Subtype.ext
      exact hfix σ σ.2
    have hblock := normal_orbit_card_le_complement_of_fixed H (J.inertia Gal(L/ℚ)) β z
      hfix' hproper
    have hcomplement : (orbit (J.inertia Gal(L/ℚ)) β)ᶜ.ncard = c := by
      have ht := Set.ncard_add_ncard_compl (orbit (J.inertia Gal(L/ℚ)) β)
      rw [hcard] at ht
      exact Nat.add_left_cancel (ht.trans hcount.symm)
    rw [hcomplement] at hblock
    have hle : q.natDegree ≤ 5*c := by
      rw [← hdegree]
      exact Nat.mul_le_mul hEbound hblock
    exact hn.not_ge hle
  exact symmetric_label_of_orbitField_degree_one hf β S hs hE

end TaylorGalois.Tail
