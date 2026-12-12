import TaylorGalois.InertiaCharacter
import TaylorGalois.NormalPlaces

/-!
# Periods under tame inertia

When a tame inertia element fixes an element of the fraction field,
its order divides the normalized valuation of that element. In particular
a slope denominator divides the corresponding root's period under a generator
of tame inertia.
-/

open NumberField IsDedekindDomain WithZero
open TaylorGalois.Reciprocal
namespace TaylorGalois.Inertia

section

variable {R G : Type*} [CommRing R] [IsDedekindDomain R] [Group G]
  [MulSemiringAction G R] {P : Ideal R} [P.IsPrime]

theorem depth_smul (hP : P ≠ ⊥) (σ : P.inertia G) {a : R} (ha : a ≠ 0) :
    depth P ((σ : G) • a) = depth P a := by
  have hs := (smul_eq_zero_iff_eq (σ : G)).not.mpr ha
  apply le_antisymm
  · apply (depth_spec hP ha _).mp
    have h := smul_mem_pow σ⁻¹ ((depth_spec hP hs _).mpr le_rfl)
    rwa [Subgroup.coe_inv, inv_smul_smul] at h
  · exact (depth_spec hP hs _).mp (smul_mem_pow σ ((depth_spec hP ha _).mpr le_rfl))

private theorem pow_eq_of_cross [Finite G] [FaithfulSMul G R]
    (hP : P ≠ ⊥) (hG : (Nat.card G : R) ∉ P)
    (σ : P.inertia G) {a b : R} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : ((σ : G) • a) * b = a * ((σ : G) • b)) :
    σ ^ depth P a = σ ^ depth P b := by
  obtain ⟨χ, hinj, hχ⟩ := exists_tame_character hP hG
  obtain ⟨d, hd, hq⟩ := hχ σ
  let m := depth P a
  let n := depth P b
  have hm : a ∈ P ^ m := (depth_spec hP ha _).mpr le_rfl
  have hn : b ∈ P ^ n := (depth_spec hP hb _).mpr le_rfl
  have hmn : a*b ∉ P ^ (m+n+1) := by
    rw [depth_spec hP (mul_ne_zero ha hb), depth_mul hP ha hb]
    exact Nat.not_succ_le_self _
  apply hinj
  rw [map_pow, map_pow, hd, ← map_pow, ← map_pow]
  apply Ideal.Quotient.eq.mpr
  apply Ideal.mem_prime_of_mul_mem_pow hP hmn
  rw [show a*b*(d^m - d^n) =
       a*((σ : G) • b - b*d^n) - ((σ : G) • a - a*d^m)*b by
       rw [mul_sub, sub_mul, hc]; ring]
  apply Ideal.sub_mem
  · rw [Nat.add_assoc, pow_add]
    exact Ideal.mul_mem_mul hm (hq n b hn)
  · rw [Nat.add_right_comm, pow_add]
    exact Ideal.mul_mem_mul (hq m a hm) hn

end

section

variable {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] (P : HeightOneSpectrum (𝓞 K))

private theorem val_div {a b : 𝓞 K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (orderOfValuation (P.valuation K)).val
      (algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K b) =
      (depth P.asIdeal a : ℤ) - depth P.asIdeal b := by
  change -(P.valuation K _).log = _
  rw [map_div₀, P.valuation_of_algebraMap, P.valuation_of_algebraMap,
    log_div (P.intValuation_ne_zero _ ha) (P.intValuation_ne_zero _ hb),
    P.intValuation_eq_exp_neg_multiplicity ha, P.intValuation_eq_exp_neg_multiplicity hb,
    log_exp, log_exp, neg_sub, neg_sub_neg]
  rfl

omit [NumberField F] in
/-- Inertia preserves the valuation. -/
theorem val_apply (σ : P.asIdeal.inertia Gal(K/F)) {x : K} (hx : x ≠ 0) :
    (orderOfValuation (P.valuation K)).val ((σ : Gal(K/F)) x) =
      (orderOfValuation (P.valuation K)).val x := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have ha : a ≠ 0 := by rintro rfl; simp at hx
  have hb' := nonZeroDivisors.ne_zero hb
  have hs (a : 𝓞 K) : (σ : Gal(K/F)) (algebraMap (𝓞 K) K a) =
      algebraMap (𝓞 K) K ((σ : Gal(K/F)) • a) := rfl
  rw [val_div P ha hb', map_div₀, hs, hs, val_div P
    ((smul_eq_zero_iff_eq _).not.mpr ha) ((smul_eq_zero_iff_eq _).not.mpr hb'),
    depth_smul P.ne_bot σ ha, depth_smul P.ne_bot σ hb']

variable [IsGalois F K]

/-- The order of a tame inertia element divides the valuation of each
nonzero element it fixes. This works equally for negative valuations. -/
theorem zpow_val_eq_one (hG : (Nat.card Gal(K/F) : 𝓞 K) ∉ P.asIdeal)
    (σ : P.asIdeal.inertia Gal(K/F)) {x : K} (hx : x ≠ 0)
    (hf : (σ : Gal(K/F)) x = x) :
    σ ^ (orderOfValuation (P.valuation K)).val x = 1 := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have ha : a ≠ 0 := by rintro rfl; simp at hx
  have hb' := nonZeroDivisors.ne_zero hb
  have hbK := RingOfIntegers.coe_ne_zero_iff.mpr hb'
  rw [map_div₀, div_eq_div_iff ((map_ne_zero_iff _ (AlgEquiv.injective _)).mpr hbK) hbK] at hf
  have hc : ((σ : Gal(K/F)) • a) * b = a * ((σ : Gal(K/F)) • b) := by
    apply IsFractionRing.injective (𝓞 K) K
    rw [map_mul, map_mul]
    exact hf
  let : FaithfulSMul Gal(K/F) (𝓞 K) := IsGaloisGroup.faithful (𝓞 F)
  rw [val_div P ha hb', zpow_sub, zpow_natCast, zpow_natCast,
    pow_eq_of_cross P.ne_bot hG σ ha hb' hc, mul_inv_cancel]

/-- If the depth of a root (in absolute value) is the ramification index
divided by d, every return time of an inertia generator is a multiple of d. -/
theorem dvd_period (hG : (Nat.card Gal(K/F) : 𝓞 K) ∉ P.asIdeal)
    (σ : P.asIdeal.inertia Gal(K/F)) {x : K} (hx : x ≠ 0) {d : ℕ}
    (hd : d * ((orderOfValuation (P.valuation K)).val x).natAbs = orderOf σ)
    {k : ℕ} (hfix : ((σ : Gal(K/F))^k) x = x) : d ∣ k := by
  have hfix' : ((σ ^ k : P.asIdeal.inertia Gal(K/F)) : Gal(K/F)) x = x := by
    rwa [Subgroup.coe_pow]
  have hz := zpow_val_eq_one P hG (σ^k) hx hfix'
  rw [← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, Int.ofNat_dvd_left,
    Int.natAbs_mul, Int.natAbs_natCast, ← hd] at hz
  have hp := orderOf_pos σ
  rw [← hd] at hp
  exact Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_mul_pos_left hp) hz

/-- At an unramified rational prime of the base field, the order of
a generator of relative tame inertia is the normalized order of p. -/
theorem exists_generator {p : ℕ} (hp : p.Prime) (hpP : (p : 𝓞 K) ∈ P.asIdeal)
    (hu : ∀ Q : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∉ Q.asIdeal ^ 2)
    (hG : (Nat.card Gal(K/F) : 𝓞 K) ∉ P.asIdeal) :
    ∃ σ : P.asIdeal.inertia Gal(K/F),
      (orderOfValuation (P.valuation K)).val (p : K) = (orderOf σ : ℤ) := by
  let : FaithfulSMul Gal(K/F) (𝓞 K) := IsGaloisGroup.faithful (𝓞 F)
  have : IsCyclic (P.asIdeal.inertia Gal(K/F)) := isCyclic_inertia P.ne_bot hG
  obtain ⟨σ,hσ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := P.asIdeal.inertia Gal(K/F))
  refine ⟨σ, ?_⟩
  let Q := P.asIdeal.under (𝓞 F)
  have hpQ : (p : 𝓞 F) ∈ Q := by
    rw [show Q = P.asIdeal.under (𝓞 F) from rfl, Ideal.mem_under, map_natCast]
    exact hpP
  have hQ : Q ≠ ⊥ := by
    intro e
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) (Ideal.mem_bot.mp (e ▸ hpQ))
  have huQ : Q.ramificationIdx ℤ = 1 := by
    by_contra h
    exact hu ⟨Q, inferInstance, hQ⟩ ((Places.ramifies_iff hp Q hpQ).mp h)
  have he : P.asIdeal.ramificationIdx ℤ = P.asIdeal.ramificationIdx (𝓞 F) := by
    rw [Ideal.ramificationIdx_tower (R := ℤ) Q P.asIdeal, huQ, one_mul]
  rw [hσ, Places.relative_card (F := F) P.asIdeal hQ, ← he]
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : P.asIdeal.LiesOver I := ⟨(Places.over_span hp P.asIdeal hpP).symm⟩
  have hp0 : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hmap : I.map (algebraMap ℤ (𝓞 K)) = Ideal.span {(p : 𝓞 K)} := by
    simp [I, Ideal.map_span]
  have hn : I.map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by
    rw [hmap]
    exact Submodule.span_singleton_eq_bot.mp.mt hp0
  change -(P.valuation K (p : K)).log = _
  rw [← map_natCast (algebraMap (𝓞 K) K) p, P.valuation_of_algebraMap,
    P.intValuation_eq_exp_neg_multiplicity hp0, log_exp, neg_neg,
    Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity I P.asIdeal hn, hmap]

end

end TaylorGalois.Inertia
