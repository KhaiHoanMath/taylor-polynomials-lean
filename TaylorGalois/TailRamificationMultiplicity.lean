import TaylorGalois.TailInertiaFibers
import TaylorGalois.TailRamificationOrbit

/-! # Ramification is bounded by the multiplicity of the reduced root -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Tail
open NumberField Polynomial Finset MulAction IntermediateField
open scoped Classical Pointwise

theorem ramification_le_rootMultiplicity
    {f : ℤ[X]} (hm : f.Monic) (hs : (ThreeTerm.overQ f).Separable)
    {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    [hL : Fact (((ThreeTerm.overQ f).map (algebraMap ℚ L)).Splits)]
    {p : ℕ} (hp : p.Prime) (J : Ideal (𝓞 L)) [J.IsMaximal]
    (hpJ : (p : 𝓞 L) ∈ J) (β : (ThreeTerm.overQ f).rootSet L) :
    (J.under (𝓞 ℚ⟮(β : L)⟯)).ramificationIdx ℤ ≤
      (f.map (algebraMap ℤ (𝓞 L ⧸ J))).rootMultiplicity
        (Ideal.Quotient.mk J (ThreeTerm.integralRoot hm β)) := by
  let F := 𝓞 L ⧸ J
  let : Field F := Ideal.Quotient.field J
  let ρ : 𝓞 L →+* F := Ideal.Quotient.mk J
  let r : (ThreeTerm.overQ f).rootSet L → F := fun i => ρ (ThreeTerm.integralRoot hm i)
  have hfac : f.map (algebraMap ℤ F) = ∏ i, (X-C (r i)) := by
    have ha : ρ.comp (algebraMap ℤ (𝓞 L)) = algebraMap ℤ F := by ext; simp
    rw [← ha, ← Polynomial.map_map, ThreeTerm.integral_factor hm hs hL.out,
      Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C, r]
  have hr (σ : J.inertia Gal(L/ℚ)) (γ : (ThreeTerm.overQ f).rootSet L) :
      r (σ • γ) = r γ := by
    have hi : ThreeTerm.integralRoot hm (σ • γ) =
        (σ : Gal(L/ℚ)) • ThreeTerm.integralRoot hm γ := by
      apply RingOfIntegers.ext
      rfl
    unfold r
    rw [hi]
    exact sub_eq_zero.mp (by
      rw [← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (σ.property _))
  have hsub : orbit (J.inertia Gal(L/ℚ)) β ⊆ {γ | r β = r γ} := by
    intro γ hγ
    obtain ⟨σ,rfl⟩ := hγ
    exact (hr σ β).symm
  have hc : {γ | r β = r γ}.ncard = (f.map (algebraMap ℤ F)).rootMultiplicity (r β) := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact fiber_card hfac (r β)
  rw [← inertia_root_orbit_card hp J hpJ β]
  exact (Set.ncard_le_ncard hsub).trans_eq hc

end TaylorGalois.Tail
