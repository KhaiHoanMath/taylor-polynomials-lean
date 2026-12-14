import TaylorGalois.FactorialShiftGaloisAction
import TaylorGalois.FactorialNewtonOrder
import TaylorGalois.TailThreeFourReduction
import TaylorGalois.TailInertiaOrderDenominator

/-!
# Actual prime inertia cycles from Newton edges and reduction

The assumptions concern coefficient orders and polynomial multiplicities;
no Galois cycle is assumed. Newton slopes force prime divisibility of
inertia, and simple nonzero reduced roots force small permutation support.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Mittag
open NumberField Polynomial Finset IsDedekindDomain Reciprocal Tail MulAction Equiv
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {f : ℤ[X]}

/-- Inertia can move only roots in the multiple zero fiber when every
nonzero reduced root is simple. -/
theorem inertia_support_le_zero_multiplicity (hm : f.Monic)
    (hs : (ThreeTerm.overQ f).Separable)
    (hK : ((ThreeTerm.overQ f).map (algebraMap ℚ K)).Splits)
    (P : HeightOneSpectrum (𝓞 K))
    (hsimple : ∀ x : 𝓞 K ⧸ P.asIdeal, x ≠ 0 →
      (f.map (algebraMap ℤ (𝓞 K ⧸ P.asIdeal))).rootMultiplicity x ≤ 1)
    (σ : P.asIdeal.inertia Gal(K/ℚ)) :
    (toPermHom (P.asIdeal.inertia Gal(K/ℚ)) ((ThreeTerm.overQ f).rootSet K) σ).support.card ≤
      (f.map (algebraMap ℤ (𝓞 K ⧸ P.asIdeal))).rootMultiplicity 0 := by
  let F := 𝓞 K ⧸ P.asIdeal
  let : Field F := Ideal.Quotient.field P.asIdeal
  let r : (ThreeTerm.overQ f).rootSet K → F := fun β =>
    Ideal.Quotient.mk P.asIdeal (ThreeTerm.integralRoot hm β)
  have hfac := ThreeFour.integral_root_reduction_factor hm hs hK P
  have hr (τ : P.asIdeal.inertia Gal(K/ℚ)) (β : (ThreeTerm.overQ f).rootSet K) :
      r (τ • β)=r β := by
    have hi : ThreeTerm.integralRoot hm (τ • β) =
        (τ : Gal(K/ℚ)) • ThreeTerm.integralRoot hm β := by
      apply RingOfIntegers.ext
      rfl
    unfold r
    rw [hi]
    exact sub_eq_zero.mp (by
      rw [← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (τ.property _))
  have hfix (β : (ThreeTerm.overQ f).rootSet K) (hb : r β ≠ 0) : σ • β=β := by
    have hc : (univ.filter fun γ => r β=r γ).card ≤ 1 := by
      rw [fiber_card hfac]
      exact hsimple _ hb
    exact card_le_one.mp hc _ (by simp [hr]) _ (by simp)
  have hsub : (toPermHom (P.asIdeal.inertia Gal(K/ℚ))
      ((ThreeTerm.overQ f).rootSet K) σ).support ⊆
        univ.filter (fun β => (0 : F)=r β) := by
    intro β hβ
    simp only [mem_filter, mem_univ, true_and]
    by_contra hb
    exact Perm.mem_support.mp hβ (hfix β (Ne.symm hb))
  exact (card_le_card hsub).trans_eq (fiber_card hfac (0 : F))

/-- A prime Newton denominator divides inertia at a place over that prime. -/
theorem exists_edge_prime_dvd_inertia [IsGalois ℚ K]
    {q : ℚ[X]} {p l r : ℕ} {w : ℤ} (hp : p.Prime)
    (h0 : q.coeff 0 ≠ 0) (hK : (q.map (algebraMap ℚ K)).Splits)
    (h : WeightInterval (@pOrder p ⟨hp⟩) (a := p) (b := 1) q l r w)
    (hlr : l < r) :
    ∃ P : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ P.asIdeal ∧
      p ∣ Nat.card (P.asIdeal.inertia Gal(K/ℚ)) := by
  obtain ⟨P,hP,e,he,_,hv⟩ := index_dvd_order K hp
  have hpP : (p : 𝓞 K) ∈ P.asIdeal := (hP p).mpr dvd_rfl
  have hd := Factorial.edge_prime_dvd_index hp (by decide) hp.one_lt h0 h hlr K hK P hP e he hv
  have hunder : P.asIdeal.under ℤ ≠ ⊥ := by
    rw [Places.over_span hp P.asIdeal hpP]
    exact Submodule.span_singleton_eq_bot.mp.mt (by exact_mod_cast hp.ne_zero)
  have heq : P.asIdeal.ramificationIdx ℤ=e := by
    exact_mod_cast (order_p_eq_ramification hp P hpP).symm.trans hv
  exact ⟨P,hpP,by rw [Places.absolute_card P.asIdeal hunder,heq]; exact hd⟩

/-- The natural action on the roots of a splitting field is faithful. -/
theorem faithful_root_action (q : ℚ[X]) [IsSplittingField ℚ K q] :
    FaithfulSMul Gal(K/ℚ) (q.rootSet K) := by
  constructor
  intro σ τ h
  apply AlgEquiv.ext
  intro x
  apply (AlgHom.mem_equalizer σ.toAlgHom τ.toAlgHom x).mp
  have hle : Algebra.adjoin ℚ (q.rootSet K) ≤
      AlgHom.equalizer σ.toAlgHom τ.toAlgHom := by
    rw [Algebra.adjoin_le_iff]
    intro y hy
    exact congrArg Subtype.val (h (⟨y,hy⟩ : q.rootSet K))
  rw [IsSplittingField.adjoin_rootSet K q] at hle
  exact hle Algebra.mem_top

/-- A Newton edge and simple nonzero reduction roots produce an actual
prime cycle in the exact splitting field. -/
theorem prime_cycle_of_integral_reduction_edge {p l r : ℕ} {w : ℤ}
    (hp : p.Prime) (hm : f.Monic) (hs : (ThreeTerm.overQ f).Separable)
    (h0 : (ThreeTerm.overQ f).coeff 0 ≠ 0)
    (h : WeightInterval (@pOrder p ⟨hp⟩) (a := p) (b := 1)
      (ThreeTerm.overQ f) l r w) (hlr : l < r)
    (hred : ∀ (F : Type) [Field F] [CharP F p],
      (f.map (algebraMap ℤ F)).rootMultiplicity 0 < 2*p ∧
      ∀ x : F, x ≠ 0 → (f.map (algebraMap ℤ F)).rootMultiplicity x ≤ 1) :
    ∃ σ : Gal((ThreeTerm.overQ f).SplittingField/ℚ),
      (toPermHom Gal((ThreeTerm.overQ f).SplittingField/ℚ)
        ((ThreeTerm.overQ f).rootSet (ThreeTerm.overQ f).SplittingField) σ).IsCycle ∧
      (toPermHom Gal((ThreeTerm.overQ f).SplittingField/ℚ)
        ((ThreeTerm.overQ f).rootSet (ThreeTerm.overQ f).SplittingField) σ).support.card=p := by
  let q := ThreeTerm.overQ f
  let L := q.SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  let : Normal ℚ L := SplittingField.instNormal q
  let : IsGalois ℚ L := ⟨⟩
  let : FaithfulSMul Gal(L/ℚ) (q.rootSet L) := faithful_root_action q
  obtain ⟨P,hP,hdiv⟩ := exists_edge_prime_dvd_inertia (K := L) hp h0
    (SplittingField.splits q) h hlr
  let F := 𝓞 L ⧸ P.asIdeal
  let : Field F := Ideal.Quotient.field P.asIdeal
  let : CharP F p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk P.asIdeal) p, Ideal.Quotient.eq_zero_iff_mem]
    exact hP)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨σ,hσ⟩ := exists_prime_orderOf_dvd_card' p hdiv
  let τ := toPermHom (P.asIdeal.inertia Gal(L/ℚ)) (q.rootSet L) σ
  have horder : orderOf τ=p := by
    rw [show τ=toPermHom (P.asIdeal.inertia Gal(L/ℚ)) (q.rootSet L) σ from rfl,
      orderOf_injective _ MulAction.toPerm_injective, hσ]
  have hsupport : τ.support.card < 2*p :=
    (inertia_support_le_zero_multiplicity hm hs (SplittingField.splits q) P (hred F).2 σ).trans_lt
      (hred F).1
  have hcycle : τ.IsCycle := Perm.isCycle_of_prime_order (horder ▸ hp)
    (by simpa only [horder] using hsupport)
  exact ⟨σ.val,hcycle,hcycle.orderOf.symm.trans horder⟩

end TaylorGalois.Mittag
