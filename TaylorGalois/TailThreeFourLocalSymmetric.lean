import TaylorGalois.TailThreeFourOrbits
import TaylorGalois.TailThreeOrbitCriterion

/-!
# The symmetric group from the dyadic three-orbit pattern

An irreducible index-four quotient with odd parameter has full symmetric
group whenever its degree is not divisible by three and the long local
orbit has length greater than three.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Tail.ThreeFour
open NumberField Polynomial Finset IsDedekindDomain Reciprocal MulAction
open scoped Classical

theorem symmetric_of_odd_parameter {u : ℤ} {m : ℕ} {f : ℤ[X]}
    (hu : Odd u) (hu0 : 0 < u) (hm : Odd m) (hmlong : 3 < m)
    (hmon : f.Monic) (hi : Irreducible (ThreeTerm.overQ f))
    (hf : f*(X-1) = X^(m+4)+C (4*u-1)*X^m-C (4*u))
    (hn : ¬3 ∣ (ThreeTerm.overQ f).natDegree) :
    Means.symmetric (ThreeTerm.overQ f) := by
  let q := ThreeTerm.overQ f
  let L := q.SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  let : Normal ℚ L := SplittingField.instNormal q
  let : IsGalois ℚ L := ⟨⟩
  let : Fact ((q.map (algebraMap ℚ L)).Splits) := ⟨SplittingField.splits q⟩
  let : IsPretransitive Gal(L/ℚ) (q.rootSet L) := by
    constructor
    intro x y
    have hx := minpoly.eq_of_irreducible hi (mem_rootSet.mp x.property).2
    have hy := minpoly.eq_of_irreducible hi (mem_rootSet.mp y.property).2
    obtain ⟨g,hg⟩ := (Normal.minpoly_eq_iff_mem_orbit L).mp (hy.symm.trans hx)
    exact ⟨g,Subtype.ext hg⟩
  obtain ⟨P,hP⟩ := prime_above L Nat.prime_two
  have hpP : (2 : 𝓞 L) ∈ P.asIdeal := (hP 2).mpr dvd_rfl
  have hsplit := SplittingField.splits q
  have hc := root_reduction_counts hmon hi.separable hsplit hf P hpP
  obtain ⟨β,hβ⟩ := card_pos.mp (hc.1.symm ▸ hm.pos)
  have hβP := (mem_filter.mp hβ).2
  have hlong := long_inertia_orbit hu hu0 hm hmon hi.separable hsplit hf P hpP β hβP
  have hcard : (orbit (P.asIdeal.inertia Gal(L/ℚ)) β).ncard = m := by
    rw [hlong,ncard_pred,hc.1]
  have hcomp : (orbit (P.asIdeal.inertia Gal(L/ℚ)) β)ᶜ.ncard = 3 := by
    have heq : {γ : q.rootSet L | ThreeTerm.integralRoot hmon γ ∈ P.asIdeal}ᶜ =
        {γ | ThreeTerm.integralRoot hmon γ-1 ∈ P.asIdeal} := by
      ext γ
      constructor
      · exact unit_root_sub_one_mem hf (ThreeTerm.integralRoot hmon γ)
          (root_label_eval hmon γ) P hpP
      · intro hγ hγ'
        have hone : (1 : 𝓞 L) ∈ P.asIdeal := by
          simpa only [sub_sub_cancel] using P.asIdeal.sub_mem hγ' hγ
        exact P.isPrime.ne_top ((Ideal.eq_top_iff_one P.asIdeal).mpr hone)
    rw [hlong,heq,ncard_pred,hc.2]
  obtain ⟨z,hz⟩ := inertia_fixed_unit_root hu hu0 hm hmon hi.separable hsplit hf P hpP
  obtain ⟨σ,hσ⟩ := dyadic_transposition hu hu0 hm hmon hi.separable hsplit hf P hpP
  have htotal : Nat.card (q.rootSet L) = q.natDegree := by
    rw [Nat.card_eq_fintype_card]
    exact card_rootSet_eq_natDegree hi.separable hsplit
  have himage := symmetric_of_long_odd_orbit_three (P.asIdeal.inertia Gal(L/ℚ)) β z hz
    hcomp (by rw [hcard]; exact hmlong) (hcard.symm ▸ hm)
    (by rwa [htotal]) ⟨σ,hσ⟩
  refine ⟨hi.separable, ?_⟩
  change (Gal.galActionHom q L).range = ⊤
  rw [← root_image]
  exact himage

end TaylorGalois.Tail.ThreeFour
