import TaylorGalois.TailPrimeOrbitCriterion
import TaylorGalois.TailPositivePrimeRamification

/-!
# Lifting a ramified root-field prime to the splitting field

A prime of the simple root field lifts to the splitting field.  The inertia
orbit formula then realizes its ramification index as an actual root orbit.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Tail
open NumberField Polynomial IntermediateField MulAction
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
theorem fixed_inertia_orbit_of_ramified_root {q : ℚ[X]} {p m c : ℕ}
    (hp : p.Prime) (hr : PrimeRamifiedRoot q p m) (hd : m+c = q.natDegree)
    (hfixed : let L := q.SplittingField
      letI : NumberField L := NumberField.of_module_finite ℚ L
      ∀ J : Ideal (𝓞 L), J.IsPrime → (p : 𝓞 L) ∈ J →
        ∃ z : q.rootSet L, ∀ σ ∈ J.inertia Gal(L/ℚ), σ (z : L) = z) :
    FixedInertiaOrbit q p c := by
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
  have hcard : (orbit (J.inertia Gal(L/ℚ)) β).ncard = m := by
    rw [inertia_root_orbit_card hp J hpJ β, ← J.over_def P, heP]
  obtain ⟨z, hz⟩ := hfixed J hJ hpJ
  exact ⟨β, z, J, hJ, hpJ, by rw [hcard]; exact hd, hz⟩

end TaylorGalois.Tail
