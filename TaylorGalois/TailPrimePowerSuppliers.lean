import TaylorGalois.TailPrimeDifferentSurplus
import TaylorGalois.TailPrimePowerDiscriminant
import TaylorGalois.TailPrimePowerComplexCriterion
import TaylorGalois.TailPositiveTotallyComplex

/-! # Root-field and inertia suppliers for prime-power final coefficients -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Tail
open NumberField Polynomial IntermediateField MulAction Module
open scoped Classical

theorem positive_prime_power_root_field_scaled {p N e k n : ℕ}
    (hp : p.Prime) (he : 0<e) (hM : N+1=p^e)
    (hk : 0<k) (hn : k≤n) (hc : k.Coprime (n+1))
    (hme : (n+1-k).Coprime e) (hlong : n<2*(n+1-k))
    (hgap : e*k<n+1-k)
    (hir : Irreducible (ThreeTerm.overQ (integral N k n).reverse)) :
    RootFieldScaledDiscrBound (ThreeTerm.overQ (integral N k n).reverse) p e (k^2) := by
  let f := (integral N k n).reverse
  let q := ThreeTerm.overQ f
  let L := q.SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  let : Fact p.Prime := ⟨hp⟩
  have hm : f.Monic := integral_reverse_monic N hk hn
  have hq : q=(positive N k n).reverse := integral_reverse_map N k n
  intro β
  let K := ℚ⟮(β : L)⟯
  let pb : PowerBasis ℚ K := IntermediateField.adjoin.powerBasis
    (IsIntegral.of_finite ℚ (β : L))
  have hmin : minpoly ℚ pb.gen=q := by
    rw [show pb=IntermediateField.adjoin.powerBasis
      (IsIntegral.of_finite ℚ (β : L)) from rfl,
      IntermediateField.adjoin.powerBasis_gen,IntermediateField.minpoly_gen]
    exact (minpoly.eq_of_irreducible_of_monic hir (mem_rootSet.mp β.property).2
      (hm.map (algebraMap ℤ ℚ))).symm
  have hi : IsIntegral ℤ pb.gen := by
    apply (isIntegral_algebraMap_iff (algebraMap K L).injective).mp
    exact (ThreeTerm.integralRoot hm β).property
  have hdeg : finrank ℚ K=n := by
    rw [pb.finrank,←pb.natDegree_minpoly,hmin,hq,reverse_positive_degree N hk hn]
  by_cases hpk : p∣k
  · have hh := positive_prime_power_field_discr_surplus K pb hi hp he hM hk hn hc
      hme hlong hpk (hmin.trans hq)
    have hmul : finrank ℚ K≤e*finrank ℚ K := Nat.le_mul_of_pos_left _ he
    exact hh.trans (Nat.add_le_add_right hmul _)
  · have hh := (positive_prime_power_constant_discr hp he hM hk hn hc hpk hgap).2
    have hb := integral_powerBasis_valuation pb hi p
    rw [hmin,hq] at hb
    have hle : padicValNat p (NumberField.discr K).natAbs≤e*n := by
      exact_mod_cast hb.trans hh
    rw [hdeg]
    exact hle.trans (Nat.le_add_right _ _)

theorem positive_root_fields_totallyComplex {N k n : ℕ}
    (hk : 0<k) (hke : Even k) (hn : k≤n) (hne : Even n)
    (hir : Irreducible (ThreeTerm.overQ (integral N k n).reverse)) :
    RootFieldsTotallyComplex (ThreeTerm.overQ (integral N k n).reverse) := by
  let f := (integral N k n).reverse
  let q := ThreeTerm.overQ f
  let L := q.SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  have hm : f.Monic := integral_reverse_monic N hk hn
  have hq : q=(positive N k n).reverse := integral_reverse_map N k n
  intro β
  let K := ℚ⟮(β : L)⟯
  let pb : PowerBasis ℚ K := IntermediateField.adjoin.powerBasis
    (IsIntegral.of_finite ℚ (β : L))
  have hmin : minpoly ℚ pb.gen=q := by
    rw [show pb=IntermediateField.adjoin.powerBasis
      (IsIntegral.of_finite ℚ (β : L)) from rfl,
      IntermediateField.adjoin.powerBasis_gen,IntermediateField.minpoly_gen]
    exact (minpoly.eq_of_irreducible_of_monic hir (mem_rootSet.mp β.property).2
      (hm.map (algebraMap ℤ ℚ))).symm
  exact positive_powerBasis_totallyComplex pb hk hke hn hne (hmin.trans hq)

theorem positive_prime_divisor_invariant_fiber {N k n p : ℕ}
    (hp : p.Prime) (hp2 : p≠2) (hM : p∣N+1)
    (hk : 0<k) (hke : Even k) (hn : k≤n)
    (hs : (ThreeTerm.overQ (integral N k n).reverse).Separable) :
    InertiaInvariantFiber (ThreeTerm.overQ (integral N k n).reverse) p
      (p^(padicValNat p k)) := by
  let q := ThreeTerm.overQ (integral N k n).reverse
  let L := q.SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  let : Fact ((q.map (algebraMap ℚ L)).Splits) := ⟨SplittingField.splits q⟩
  intro J hJ hpJ
  have hJ0 : J≠⊥ := fun he=>
    (Nat.cast_ne_zero.mpr hp.ne_zero) (Ideal.mem_bot.mp (he ▸ hpJ))
  let : J.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hJ0 hJ
  exact positive_prime_divisor_inertia_fiber hp hp2 hM hk hke hn hs J hpJ

end TaylorGalois.Tail
