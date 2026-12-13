import TaylorGalois.TailLocalRamificationOrder
import TaylorGalois.TailDiscriminantTower

/-!
# Local exponents in the absolute field discriminant

The exponent of a rational prime in the field discriminant is the sum of
the local different exponents, weighted by residue degrees. This is an
identity for the full ring of integers, with no monogenicity assumption.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Tail
open NumberField UniqueFactorizationMonoid Finset
open scoped Classical

private theorem valuation_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {p : ℕ} [Fact p.Prime] (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat p (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValNat.mul (hf a (mem_insert_self _ _))
        (Finset.prod_ne_zero_iff.mpr (fun i hi => hf i (mem_insert_of_mem hi))),
      ih (fun i hi => hf i (mem_insert_of_mem hi))]

variable {K : Type*} [Field K] [NumberField K]

theorem prime_ideal_norm_valuation {p : ℕ} (hp : p.Prime)
    (P : Ideal (𝓞 K)) (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    padicValNat p P.absNorm =
      if P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)
      then P.inertiaDeg ℤ else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let : P.IsPrime := hP
  let : P.IsMaximal := hP.isMaximal hP0
  have hp0 : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simpa using (Int.natCast_ne_zero.mpr hp.ne_zero)
  let : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  let : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal :=
    (inferInstance : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsPrime).isMaximal hp0
  split_ifs with h
  · have ho := (IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 K)).mp h
    let : P.LiesOver (Ideal.span {(p : ℤ)}) := ho.2
    rw [← Ideal.natAbs_pow_inertiaDeg (p : ℤ) P]
    simp
  · apply padicValNat.eq_zero_of_not_dvd
    intro hd
    obtain ⟨q, n, _, hqP, hq, hN⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp
      (hp.dvd_of_dvd_pow (hN ▸ hd))
    subst q
    apply h
    apply (IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 K)).mpr
    exact ⟨hP, ⟨(Places.over_span hp P hqP).symm⟩⟩

theorem ideal_norm_valuation_sum {p : ℕ} (hp : p.Prime)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    padicValNat p I.absNorm =
      ∑ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K),
        (normalizedFactors I).count P * P.inertiaDeg ℤ := by
  let : Fact p.Prime := ⟨hp⟩
  let S := (normalizedFactors I).toFinset
  let T := IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)
  have hfac : I = ∏ P ∈ S, P ^ (normalizedFactors I).count P := by
    rw [← Finset.prod_multiset_count]
    exact (Ideal.prod_normalizedFactors_eq_self hI).symm
  have hval : padicValNat p I.absNorm =
      ∑ P ∈ S, (normalizedFactors I).count P * padicValNat p P.absNorm := by
    conv_lhs => rw [hfac]
    rw [map_prod, valuation_finset_prod]
    · simp only [map_pow, padicValNat.pow]
    · intro P hP
      rw [map_pow]
      apply pow_ne_zero
      exact Ideal.absNorm_eq_zero_iff.not.mpr
        (ne_zero_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hP))
  rw [hval]
  have hlocal (P : Ideal (𝓞 K)) (hP : P ∈ S) :
      padicValNat p P.absNorm = if P ∈ T then P.inertiaDeg ℤ else 0 := by
    have hf := prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
    exact prime_ideal_norm_valuation hp P (Ideal.isPrime_of_prime hf) hf.ne_zero
  calc
    ∑ P ∈ S, (normalizedFactors I).count P * padicValNat p P.absNorm =
        ∑ P ∈ S ∩ T, (normalizedFactors I).count P * padicValNat p P.absNorm := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro P hPS hPST
      have hPT : P ∉ T := fun h => hPST (mem_inter.mpr ⟨hPS, h⟩)
      rw [hlocal P hPS, if_neg hPT, mul_zero]
    _ = ∑ P ∈ S ∩ T, (normalizedFactors I).count P * P.inertiaDeg ℤ := by
      apply Finset.sum_congr rfl
      intro P hP
      rw [hlocal P (mem_inter.mp hP).1, if_pos (mem_inter.mp hP).2]
    _ = ∑ P ∈ T, (normalizedFactors I).count P * P.inertiaDeg ℤ := by
      apply Finset.sum_subset Finset.inter_subset_right
      intro P hPT hPST
      have hPS : P ∉ normalizedFactors I := by
        intro h
        exact hPST (mem_inter.mpr ⟨Multiset.mem_toFinset.mpr h, hPT⟩)
      rw [Multiset.count_eq_zero.mpr hPS, zero_mul]

theorem field_discriminant_valuation_sum {p : ℕ} (hp : p.Prime) :
    padicValNat p (NumberField.discr K).natAbs =
      ∑ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K),
        (normalizedFactors (differentIdeal ℤ (𝓞 K))).count P * P.inertiaDeg ℤ := by
  rw [← NumberField.absNorm_differentIdeal K (𝓞 K)]
  exact ideal_norm_valuation_sum hp _ differentIdeal_ne_bot

/-- The local degree budget, indexed by the actual primes above `p`. -/
theorem ramification_inertia_finset_sum {p : ℕ} (hp : p.Prime) :
    (∑ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K),
      P.ramificationIdx ℤ * P.inertiaDeg ℤ) = Module.finrank ℚ K := by
  let q : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hq0 : q ≠ ⊥ := by
    simpa [q] using (Int.natCast_ne_zero.mpr hp.ne_zero)
  let : q.IsPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  let : q.IsMaximal := (inferInstance : q.IsPrime).isMaximal hq0
  have h := Ideal.sum_ramification_inertia_eq_finrank q (𝓞 K)
  calc
    _ = ∑ P : q.primesOver (𝓞 K),
        P.val.ramificationIdx ℤ * P.val.inertiaDeg ℤ :=
      Finset.sum_subtype (IsDedekindDomain.primesOverFinset q (𝓞 K))
        (fun _ => IsDedekindDomain.mem_primesOverFinset_iff hq0 (𝓞 K))
        (fun P => P.ramificationIdx ℤ * P.inertiaDeg ℤ)
    _ = Module.finrank ℚ K := by
      simpa only [IsFractionRing.finrank_eq ℤ ℚ (𝓞 K) K] using h

end TaylorGalois.Tail
