import TaylorGalois.TailPrimeOrbitLift
import TaylorGalois.TailOrbitDivisibility
import TaylorGalois.TailMinkowskiThree

/-!
# A prime-three criterion without an inertia-fixed root

The strengthened Minkowski bound limits the orbit field to degree four.
An odd inertia orbit excludes even block counts; the remaining block
count three is excluded when three does not divide the complement.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Tail
open NumberField Polynomial IntermediateField MulAction Equiv
open scoped Classical Pointwise

/-- An actual inertia orbit of the specified length in the splitting field. -/
def InertiaOrbitLength (q : ℚ[X]) (p m : ℕ) : Prop :=
  let L := q.SplittingField
  letI : NumberField L := NumberField.of_module_finite ℚ L
  ∃ (β : q.rootSet L) (J : Ideal (𝓞 L)),
    J.IsPrime ∧ (p : 𝓞 L) ∈ J ∧ (orbit (J.inertia Gal(L/ℚ)) β).ncard = m

set_option backward.isDefEq.respectTransparency false in
theorem inertia_orbit_length_of_ramified_root {q : ℚ[X]} {p m : ℕ}
    (hp : p.Prime) (hr : PrimeRamifiedRoot q p m) : InertiaOrbitLength q p m := by
  let L := q.SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  let : Normal ℚ L := SplittingField.instNormal q
  let : IsGalois ℚ L := ⟨⟩
  obtain ⟨β, P, hP, hpP, heP⟩ := hr
  let K := ℚ⟮(β : L)⟯
  let : P.IsPrime := hP
  obtain ⟨⟨J, hJ, hJP⟩⟩ := (inferInstance : Nonempty (P.primesOver (𝓞 L)))
  let : J.IsPrime := hJ
  have hpJ : (p : 𝓞 L) ∈ J := by
    rw [J.over_def P, Ideal.mem_under] at hpP
    simpa only [map_natCast] using hpP
  refine ⟨β, J, hJ, hpJ, ?_⟩
  rw [inertia_root_orbit_card hp J hpJ β, ← J.over_def P, heP]

theorem subfield_degree_le_four_of_discr_bound
    {K : Type*} [Field K] [NumberField K]
    (E : Type*) [Field E] [NumberField E] [Algebra E K]
    (pb : PowerBasis ℚ K) (hi : IsIntegral ℤ pb.gen)
    (he : ∃ e : ℕ, (NumberField.discr E).natAbs = 3^e)
    (hv : padicValRat 3 (minpoly ℚ pb.gen).discr ≤ Module.finrank ℚ K) :
    Module.finrank ℚ E ≤ 4 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨e, he, hb⟩ := subfield_prime_power_exponent_le E pb hi 3 he hv
  exact three_power_le_four E (by rw [he]) hb

set_option backward.isDefEq.respectTransparency false in
/-- The odd-orbit criterion at three needs no inertia-fixed root. -/
theorem symmetric_of_prime_three_odd_orbit {f : ℤ[X]} {m c : ℕ}
    (hm : f.Monic) (hf : Irreducible (ThreeTerm.overQ f))
    (hv : padicValRat 3 (ThreeTerm.overQ f).discr ≤ (ThreeTerm.overQ f).natDegree)
    (hs : InertiaSwapsAway (ThreeTerm.overQ f) 3)
    (ho : InertiaOrbitLength (ThreeTerm.overQ f) 3 m)
    (hmc : m+c = (ThreeTerm.overQ f).natDegree)
    (hodd : Odd m) (hc : ¬3 ∣ c) (hn : 4*c < (ThreeTerm.overQ f).natDegree) :
    Means.symmetric (ThreeTerm.overQ f) := by
  let q := ThreeTerm.overQ f
  let L := q.SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  let : Normal ℚ L := SplittingField.instNormal q
  let : IsGalois ℚ L := ⟨⟩
  let : Fact ((q.map (algebraMap ℚ L)).Splits) := ⟨SplittingField.splits q⟩
  obtain ⟨β, J, hJ, hpJ, hcount⟩ := ho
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
  have hEbound : Module.finrank ℚ E ≤ 4 := by
    apply subfield_degree_le_four_of_discr_bound E pb hInt hpow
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
  have hblocks : (orbit Gal(L/ℚ) (orbit H β)).ncard = Module.finrank ℚ E := by
    have hb : IsBlock Gal(L/ℚ) (orbit H β) := IsBlock.orbit_of_normal β
    have hh := hb.ncard_block_mul_ncard_orbit_eq ⟨β, mem_orbit_self β⟩
    rw [hcard] at hh
    have hbpos : 0 < (orbit H β).ncard := (Set.ncard_pos).mpr ⟨β, mem_orbit_self β⟩
    apply Nat.eq_of_mul_eq_mul_left hbpos
    simpa only [mul_comm] using hh.trans hdegree.symm
  have hE : Module.finrank ℚ E = 1 := by
    rcases normal_orbit_small_or_numBlocks_dvd H (J.inertia Gal(L/ℚ)) β with hsmall | hdiv
    · have hcomplement : (orbit (J.inertia Gal(L/ℚ)) β)ᶜ.ncard = c := by
        have ht := Set.ncard_add_ncard_compl (orbit (J.inertia Gal(L/ℚ)) β)
        rw [hcard, hcount] at ht
        exact Nat.add_left_cancel (ht.trans hmc.symm)
      rw [hcomplement] at hsmall
      have hle : q.natDegree ≤ 4*c := by
        rw [← hdegree]
        exact Nat.mul_le_mul hEbound hsmall
      exact False.elim (hn.not_ge hle)
    · rw [hblocks, hcount] at hdiv
      have hrn : Module.finrank ℚ E ∣ q.natDegree := ⟨_, hdegree.symm⟩
      have hrc : Module.finrank ℚ E ∣ c := by
        have hh := Nat.dvd_sub hrn hdiv
        rw [← hmc, Nat.add_sub_cancel_left] at hh
        exact hh
      have hrOdd : Odd (Module.finrank ℚ E) := hodd.of_dvd_nat hdiv
      have hrpos : 0 < Module.finrank ℚ E := Module.finrank_pos
      by_contra he
      have hr3 : Module.finrank ℚ E = 3 := by
        obtain ⟨a, ha⟩ := hrOdd
        omega
      exact hc (hr3 ▸ hrc)
  exact symmetric_label_of_orbitField_degree_one hf β S hs hE

end TaylorGalois.Tail
