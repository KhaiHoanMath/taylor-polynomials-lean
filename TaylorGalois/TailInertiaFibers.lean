import TaylorGalois.TailSimpleInertia
import TaylorGalois.TailThreeTripleReduction

/-!
# Inertia fixes every reduction fiber

The labels reducing to a residue-field element form an invariant set
whose cardinality is exactly the multiplicity of that reduced root.
For the multiplier-two section and an index divisible by three but not
nine, the fiber above minus one therefore has cardinality three.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Tail
open NumberField Polynomial Finset MulAction
open scoped Classical Pointwise

variable {f : ℤ[X]} {L : Type*} [Field L] [NumberField L]
    [hL : Fact (((ThreeTerm.overQ f).map (algebraMap ℚ L)).Splits)]

theorem inertia_reduction_fiber (hm : f.Monic)
    (hs : (ThreeTerm.overQ f).Separable)
    (P : Ideal (𝓞 L)) [P.IsMaximal] (x : 𝓞 L ⧸ P) :
    ∃ S : Set ((ThreeTerm.overQ f).rootSet L),
      IsFixedBlock (P.inertia Gal(L/ℚ)) S ∧
      S.ncard = (f.map (algebraMap ℤ (𝓞 L ⧸ P))).rootMultiplicity x := by
  let F := 𝓞 L ⧸ P
  let : Field F := Ideal.Quotient.field P
  let ρ : 𝓞 L →+* F := Ideal.Quotient.mk P
  let r : (ThreeTerm.overQ f).rootSet L → F := fun i => ρ (ThreeTerm.integralRoot hm i)
  have hfac : f.map (algebraMap ℤ F) = ∏ i, (X-C (r i)) := by
    have ha : ρ.comp (algebraMap ℤ (𝓞 L)) = algebraMap ℤ F := by ext; simp
    rw [← ha,← Polynomial.map_map,ThreeTerm.integral_factor hm hs hL.out,
      Polynomial.map_prod]
    simp only [Polynomial.map_sub,map_X,map_C,r]
  have hr (σ : P.inertia Gal(L/ℚ)) (β : (ThreeTerm.overQ f).rootSet L) :
      r (σ • β) = r β := by
    have hi : ThreeTerm.integralRoot hm (σ • β) =
        (σ : Gal(L/ℚ)) • ThreeTerm.integralRoot hm β := by
      apply RingOfIntegers.ext
      rfl
    unfold r
    rw [hi]
    exact sub_eq_zero.mp (by
      rw [← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (σ.property _))
  refine ⟨{β | x = r β},?_,?_⟩
  · intro σ
    ext β
    constructor
    · rintro ⟨γ,hγ,rfl⟩
      change x = r (σ • γ)
      rw [hr]
      exact hγ
    · intro hβ
      refine ⟨σ⁻¹ • β,?_,smul_inv_smul σ β⟩
      change x = r (σ⁻¹ • β)
      rw [hr]
      exact hβ
  · rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_subtype]
    exact fiber_card hfac x

theorem positive_two_inertia_triple_fiber {k n : ℕ} (hk : 0 < k)
    (hke : Even k) (h3k : 3 ∣ k) (h9k : ¬9 ∣ k) (hn : k ≤ n)
    {K : Type*} [Field K] [NumberField K]
    [Fact (((ThreeTerm.overQ (integral 2 k n).reverse).map (algebraMap ℚ K)).Splits)]
    (hs : (ThreeTerm.overQ (integral 2 k n).reverse).Separable)
    (P : Ideal (𝓞 K)) [P.IsMaximal] (hP : (3 : 𝓞 K) ∈ P) :
    ∃ S : Set ((ThreeTerm.overQ (integral 2 k n).reverse).rootSet K),
      IsFixedBlock (P.inertia Gal(K/ℚ)) S ∧ S.ncard = 3 := by
  let F := 𝓞 K ⧸ P
  let : Field F := Ideal.Quotient.field P
  let ρ : 𝓞 K →+* F := Ideal.Quotient.mk P
  have : CharP F 3 := (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr (by
    rw [← map_natCast ρ (3 : ℕ),Ideal.Quotient.eq_zero_iff_mem]
    exact hP)
  obtain ⟨S,hS,hc⟩ := inertia_reduction_fiber (integral_reverse_monic 2 hk hn) hs P (-1)
  exact ⟨S,hS,hc.trans (positive_two_mod_three_triple hk hke h3k h9k hn F)⟩

end TaylorGalois.Tail
