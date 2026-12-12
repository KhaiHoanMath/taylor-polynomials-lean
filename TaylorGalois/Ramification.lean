import TaylorGalois.ReciprocalPlaces
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.NumberTheory.RamificationInertia.Galois

/-!
# The index of a place divides the order of a Galois group

We retain the integer normalization on the extension. This normalization
is needed for the denominator of a slope to divide the ramification index.
-/

open NumberField IsDedekindDomain WithZero
namespace TaylorGalois.Reciprocal

private theorem absolute_index (K : Type*) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) (M : ℕ)
    (hd : ∀ J : Ideal (𝓞 K), J.IsPrime → J.LiesOver (Ideal.span {(p : ℤ)}) →
      J.ramificationIdx ℤ ∣ M) :
    ∃ P : HeightOneSpectrum (𝓞 K), (∀ m : ℕ, (m : 𝓞 K) ∈ P.asIdeal ↔ p ∣ m) ∧
      ∃ e : ℕ, 0 < e ∧ e ∣ M ∧
        (orderOfValuation (P.valuation K)).val (p : K) = e := by
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpn : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have : I.IsPrime := (Ideal.span_singleton_prime hpn).mpr (Nat.prime_iff_prime_int.mp hp)
  obtain ⟨⟨J,hJ,hJI⟩⟩ := (inferInstance : Nonempty (I.primesOver (𝓞 K)))
  have hm (m : ℕ) : (m : 𝓞 K) ∈ J ↔ p ∣ m := by
    rw [← Int.natCast_dvd_natCast, ← Ideal.mem_span_singleton]
    change (m : 𝓞 K) ∈ J ↔ (m : ℤ) ∈ I
    rw [J.over_def I, Ideal.under, Ideal.mem_comap, map_natCast]
  have hp0 : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hn : J ≠ ⊥ := by
    intro h
    exact hp0 (Ideal.mem_bot.mp (h ▸ (hm p).mpr (dvd_refl p)))
  let P : HeightOneSpectrum (𝓞 K) := ⟨J,hJ,hn⟩
  refine ⟨P,hm,J.ramificationIdx ℤ,J.ramificationIdx_pos ℤ,hd J hJ hJI,?_⟩
  · have hmap : I.map (algebraMap ℤ (𝓞 K)) = Ideal.span {(p : 𝓞 K)} := by
      simp [I, Ideal.map_span]
    have hn' : I.map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by
      rw [hmap]
      exact Submodule.span_singleton_eq_bot.mp.mt hp0
    change -(P.valuation K (p : K)).log = _
    rw [← map_natCast (algebraMap (𝓞 K) K) p, P.valuation_of_algebraMap,
      P.intValuation_eq_exp_neg_multiplicity hp0, log_exp, neg_neg]
    change (multiplicity J (Ideal.span {(p : 𝓞 K)}) : ℤ) = _
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity I J hn', hmap]

theorem index_dvd_order (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    {p : ℕ} (hp : p.Prime) :
    ∃ P : HeightOneSpectrum (𝓞 K), (∀ m : ℕ, (m : 𝓞 K) ∈ P.asIdeal ↔ p ∣ m) ∧
      ∃ e : ℕ, 0 < e ∧ e ∣ Nat.card Gal(K/ℚ) ∧
        (orderOfValuation (P.valuation K)).val (p : K) = e := by
  apply absolute_index K hp
  intro J hJ hJI
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : J.LiesOver I := hJI
  have : I.IsPrime := Ideal.isPrime_of_liesOver J I
  have he := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn I (𝓞 K) Gal(K/ℚ)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx I J Gal(K/ℚ)] at he
  rw [← he]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

/-- If the ground field is unramified at p, the absolute order of p
in a relative Galois extension divides its relative Galois group order. -/
theorem index_dvd_relative (F : Type*) [Field F] [NumberField F]
    (K : Type*) [Field K] [NumberField K] [Algebra F K] [IsGalois F K]
    {p : ℕ} (hp : p.Prime)
    (hu : ∀ P : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∉ P.asIdeal ^ 2) :
    ∃ P : HeightOneSpectrum (𝓞 K), (∀ m : ℕ, (m : 𝓞 K) ∈ P.asIdeal ↔ p ∣ m) ∧
      ∃ e : ℕ, 0 < e ∧ e ∣ Nat.card Gal(K/F) ∧
        (orderOfValuation (P.valuation K)).val (p : K) = e := by
  apply absolute_index K hp
  intro J hJ hJI
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  let Q := J.under (𝓞 F)
  have : J.LiesOver I := hJI
  have : Q.IsPrime := by unfold Q; infer_instance
  have : J.LiesOver Q := by unfold Q; infer_instance
  have : Q.LiesOver I := Ideal.LiesOver.tower_bot J Q I
  have hmap : I.map (algebraMap ℤ (𝓞 F)) = Ideal.span {(p : 𝓞 F)} := by
    simp [I, Ideal.map_span]
  have hpQ : (p : 𝓞 F) ∈ Q := by
    rw [← Ideal.span_singleton_le_iff_mem, ← hmap]
    exact Ideal.map_le_of_le_comap (Q.over_def I).le
  have hQ : Q ≠ ⊥ := by
    intro e
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) (Ideal.mem_bot.mp (e ▸ hpQ))
  have hI : I ≠ ⊥ := Submodule.span_singleton_eq_bot.mp.mt (by exact_mod_cast hp.ne_zero)
  have huQ : Q.ramificationIdx ℤ = 1 := by
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx I Q hI]
    apply Ideal.ramificationIdx'_spec
    · rw [hmap, pow_one, Ideal.span_singleton_le_iff_mem]
      exact hpQ
    · rw [hmap, Ideal.span_singleton_le_iff_mem]
      exact hu ⟨Q, inferInstance, hQ⟩
  rw [Ideal.ramificationIdx_tower (R := ℤ) Q J, huQ, one_mul]
  have he := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn Q (𝓞 K) Gal(K/F)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx Q J Gal(K/F)] at he
  rw [← he]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

end TaylorGalois.Reciprocal
