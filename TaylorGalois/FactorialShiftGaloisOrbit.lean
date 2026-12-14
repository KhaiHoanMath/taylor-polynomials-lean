import TaylorGalois.FactorialShiftGaloisInertia
import TaylorGalois.TailThreeFourOrbits

/-! # The full zero inertia orbit for the long shifted Newton edge -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace TaylorGalois.Mittag
open NumberField Polynomial Finset IsDedekindDomain Reciprocal Tail MulAction Equiv Set
open scoped Classical Pointwise

variable {K : Type*} [Field K] [NumberField K] {f : ℤ[X]}

def integralZeroFiber (hm : f.Monic) (P : HeightOneSpectrum (𝓞 K)) :
    Set ((ThreeTerm.overQ f).rootSet K) :=
  {β | ThreeTerm.integralRoot hm β ∈ P.asIdeal}

theorem integralZeroFiber_fixed (hm : f.Monic) (P : HeightOneSpectrum (𝓞 K)) :
    IsFixedBlock (P.asIdeal.inertia Gal(K/ℚ)) (integralZeroFiber hm P) := by
  have hmem (σ : P.asIdeal.inertia Gal(K/ℚ))
      (β : (ThreeTerm.overQ f).rootSet K) (hβ : β ∈ integralZeroFiber hm P) :
      σ • β ∈ integralZeroFiber hm P := by
    change ThreeTerm.integralRoot hm ((σ : Gal(K/ℚ)) • β) ∈ P.asIdeal
    rw [ThreeFour.integralRoot_smul]
    have hh := P.asIdeal.add_mem (σ.property (ThreeTerm.integralRoot hm β)) hβ
    simpa only [sub_add_cancel] using hh
  intro σ
  ext β
  constructor
  · rintro ⟨γ,hγ,rfl⟩
    exact hmem σ γ hγ
  · intro hβ
    exact ⟨σ⁻¹ • β,hmem σ⁻¹ β hβ,smul_inv_smul σ β⟩

theorem integralZeroFiber_card (hm : f.Monic)
    (hs : (ThreeTerm.overQ f).Separable)
    (hK : ((ThreeTerm.overQ f).map (algebraMap ℚ K)).Splits)
    (P : HeightOneSpectrum (𝓞 K)) :
    (integralZeroFiber hm P).ncard =
      (f.map (algebraMap ℤ (𝓞 K ⧸ P.asIdeal))).rootMultiplicity 0 := by
  let F := 𝓞 K ⧸ P.asIdeal
  let : Field F := Ideal.Quotient.field P.asIdeal
  have hfac := ThreeFour.integral_root_reduction_factor hm hs hK P
  have hc := fiber_card hfac (0 : F)
  rw [integralZeroFiber, ThreeFour.ncard_pred]
  have hfin : (univ.filter fun β : (ThreeTerm.overQ f).rootSet K =>
      ThreeTerm.integralRoot hm β ∈ P.asIdeal) =
      univ.filter (fun β : (ThreeTerm.overQ f).rootSet K =>
        (0 : F)=Ideal.Quotient.mk P.asIdeal (ThreeTerm.integralRoot hm β)) := by
    ext β
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hh
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr hh).symm
    · intro hh
      exact Ideal.Quotient.eq_zero_iff_mem.mp hh.symm
  rw [hfin]
  exact hc

/-- Every root outside the zero fiber is fixed, since its reduction
fiber contains at most one label. -/
theorem inertia_fixes_outside_zero (hm : f.Monic)
    (hs : (ThreeTerm.overQ f).Separable)
    (hK : ((ThreeTerm.overQ f).map (algebraMap ℚ K)).Splits)
    (P : HeightOneSpectrum (𝓞 K))
    (hsimple : ∀ x : 𝓞 K ⧸ P.asIdeal, x ≠ 0 →
      (f.map (algebraMap ℤ (𝓞 K ⧸ P.asIdeal))).rootMultiplicity x ≤ 1)
    (σ : P.asIdeal.inertia Gal(K/ℚ))
    (β : (ThreeTerm.overQ f).rootSet K) (hβ : β ∉ integralZeroFiber hm P) : σ • β=β := by
  let F := 𝓞 K ⧸ P.asIdeal
  let : Field F := Ideal.Quotient.field P.asIdeal
  let r : (ThreeTerm.overQ f).rootSet K → F := fun γ =>
    Ideal.Quotient.mk P.asIdeal (ThreeTerm.integralRoot hm γ)
  have hr : r (σ • β)=r β := by
    have hi : ThreeTerm.integralRoot hm (σ • β) =
        (σ : Gal(K/ℚ)) • ThreeTerm.integralRoot hm β := by
      apply RingOfIntegers.ext
      rfl
    change Ideal.Quotient.mk P.asIdeal (ThreeTerm.integralRoot hm (σ • β)) = _
    rw [hi]
    exact sub_eq_zero.mp (by
      rw [← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (σ.property _))
  have hb : r β ≠ 0 := by
    intro hz
    exact hβ (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hc : (univ.filter fun γ => r β=r γ).card ≤ 1 := by
    rw [fiber_card (ThreeFour.integral_root_reduction_factor hm hs hK P)]
    exact hsimple _ hb
  exact card_le_one.mp hc _ (by simp [hr]) _ (by simp)

/-- If the initial Newton denominator equals the size of the zero
reduction fiber, that entire fiber is one inertia orbit. -/
theorem initial_edge_zero_orbit [IsGalois ℚ K] {p d : ℕ} {w : ℤ}
    (hp : p.Prime) (hd : 0 < d) (hm : f.Monic)
    (hs : (ThreeTerm.overQ f).Separable)
    (h0 : (ThreeTerm.overQ f).coeff 0 ≠ 0)
    (hK : ((ThreeTerm.overQ f).map (algebraMap ℚ K)).Splits)
    (hedge : WeightInterval (@pOrder p ⟨hp⟩) (a := d) (b := 1)
      (ThreeTerm.overQ f) 0 d w)
    (P : HeightOneSpectrum (𝓞 K))
    (hP : ∀ m : ℕ, (m : 𝓞 K) ∈ P.asIdeal ↔ p ∣ m)
    (e : ℕ) (he : 0 < e)
    (hv : (orderOfValuation (P.valuation K)).val (p : K)=e)
    (hcount : (f.map (algebraMap ℤ (𝓞 K ⧸ P.asIdeal))).rootMultiplicity 0=d) :
    ∃ β : (ThreeTerm.overQ f).rootSet K,
      orbit (P.asIdeal.inertia Gal(K/ℚ)) β=integralZeroFiber hm P ∧
      (orbit (P.asIdeal.inertia Gal(K/ℚ)) β).ncard=d := by
  let : Fact p.Prime := ⟨hp⟩
  let v := orderOfValuation (P.valuation K)
  have H := Factorial.weightInterval_map_scaled (algebraMap ℚ K) v he (fun x hx => by
    change (orderOfValuation (P.valuation K)).val (x : K)=(e : ℤ)*padicValRat p x
    rw [scaled_order K P hp hP x hx,hv]) hedge
  have hc0 : ((ThreeTerm.overQ f).map (algebraMap ℚ K)).coeff 0 ≠ 0 := by simpa using h0
  obtain ⟨x,hx,hx0,hxv⟩ := Factorial.exists_root_on_edge (by exact_mod_cast hd) hK hc0 H hd
  have hxn : x ∈ (ThreeTerm.overQ f).rootSet K := by
    rw [mem_rootSet_of_ne (by intro hz; exact h0 (hz ▸ rfl))]
    simpa only [aeval_def, eval₂_eq_eval_map, IsRoot.def] using hx
  let β : (ThreeTerm.overQ f).rootSet K := ⟨x,hxn⟩
  have hβv : (d : ℤ)*v.val (β : K)=v.val (p : K) := by
    calc
      _ = (e : ℤ) := by simpa only [mul_one] using hxv
      _ = _ := hv.symm
  have hβP : β ∈ integralZeroFiber hm P := by
    by_contra hh
    have hz := order_eq_zero_of_not_mem P hh
    change v.val (β : K)=0 at hz
    rw [hz,hv,mul_zero] at hβv
    omega
  have hsub : orbit (P.asIdeal.inertia Gal(K/ℚ)) β ⊆ integralZeroFiber hm P := by
    rintro γ ⟨σ,rfl⟩
    have hmem := smul_mem_smul_set (a := σ) hβP
    rw [integralZeroFiber_fixed hm P] at hmem
    exact hmem
  have hcard : (integralZeroFiber hm P).ncard=d :=
    (integralZeroFiber_card hm hs hK P).trans hcount
  have hdiv := inertia_orbit_dvd_of_order hp (show d.Coprime 1 by simp) P
    ((hP p).mpr dvd_rfl) (β : K) (0 : ℚ)
    (by simpa only [map_zero, sub_zero, Nat.cast_one, one_mul] using hβv)
  rw [← root_orbit_card_eq (f := ThreeTerm.overQ f) _ β] at hdiv
  have horbit : (orbit (P.asIdeal.inertia Gal(K/ℚ)) β).ncard=d := by
    apply le_antisymm ((Set.ncard_le_ncard hsub).trans_eq hcard)
    exact Nat.le_of_dvd ((Set.ncard_pos (Set.toFinite _)).mpr ⟨β,mem_orbit_self β⟩) hdiv
  exact ⟨β,Set.eq_of_subset_of_ncard_le hsub (by rw [hcard,horbit]),horbit⟩

end TaylorGalois.Mittag
