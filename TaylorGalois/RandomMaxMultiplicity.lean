import TaylorGalois.RandomMultiplicityTail
import TaylorGalois.RandomXAdic

/-!
# A finite tail bound for the largest factor multiplicity

A factor occurring at least 2t times has its t-th power of degree at most
n/2. Summing these distinct prime powers costs one actual averaged
discrepancy. The reciprocal prime-square sum supplies geometric decay.
The possible factor X is treated by its exact coefficient-prefix event.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical BigOperators

variable {K : Type*} [Field K]

theorem monic_pow_injective {f g : K[X]} (hf : f.Monic) (hg : g.Monic)
    {t : ℕ} (ht : 0 < t) (he : f^t=g^t) : f=g := by
  have hh := congrArg normalizedFactors he
  rw [normalizedFactors_pow,normalizedFactors_pow] at hh
  have hn : normalizedFactors f = normalizedFactors g := by
    apply Multiset.ext.mpr
    intro P
    have hp := congrArg (Multiset.count P) hh
    simp only [Multiset.count_nsmul] at hp
    exact Nat.eq_of_mul_eq_mul_left ht hp
  rw [←monic_prod_normalizedFactors K hf,←monic_prod_normalizedFactors K hg,hn]

theorem pow_dvd_of_count_le {f P : K[X]} (hf : f.Monic) {t : ℕ}
    (ht : t ≤ (normalizedFactors f).count P) : P^t ∣ f := by
  have hh := Multiset.prod_dvd_prod_of_le (Multiset.le_count_iff_replicate_le.mp ht)
  simpa only [Multiset.prod_replicate,monic_prod_normalizedFactors K hf] using hh

theorem sum_unitPrime_reciprocal_power_le [Fintype K] (ℓ : ℕ) {t : ℕ} (ht : 2 ≤ t) :
    (∑ P ∈ unitPrimePolynomialsUpTo K ℓ,
      (Fintype.card K : ℝ)⁻¹^(t*P.natDegree)) ≤ (3/4:ℝ)*(1/2:ℝ)^(t-2) := by
  let r : ℝ := (Fintype.card K : ℝ)⁻¹
  have hr : 0 ≤ r := by positivity
  have hrh : r ≤ (1/2:ℝ) := by
    have hq : (2:ℝ) ≤ Fintype.card K := by
      exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := K))
    simpa only [r,one_div] using inv_anti₀ (by norm_num : (0:ℝ)<2) hq
  have hr1 : r ≤ 1 := hrh.trans (by norm_num)
  have hterm (P : K[X]) (hP : P ∈ unitPrimePolynomialsUpTo K ℓ) :
      r^(t*P.natDegree) ≤ (r^P.natDegree)^2*(1/2:ℝ)^(t-2) := by
    have hd : 1 ≤ P.natDegree := ((mem_unitPrimePolynomialsUpTo K ℓ P).mp hP).2.2.1.natDegree_pos
    have he : t*P.natDegree = 2*P.natDegree+(t-2)*P.natDegree := by
      calc
        _ = (2+(t-2))*P.natDegree := by congr 1; omega
        _ = _ := Nat.add_mul _ _ _
    rw [he,pow_add]
    rw [Nat.mul_comm 2 P.natDegree,pow_mul]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (pow_le_pow_of_le_one hr hr1 (Nat.le_mul_of_pos_right _ hd)).trans
      (pow_le_pow_left₀ hr hrh _)
  calc
    _ ≤ ∑ P ∈ unitPrimePolynomialsUpTo K ℓ,(r^P.natDegree)^2*(1/2:ℝ)^(t-2) := sum_le_sum hterm
    _ = (∑ P ∈ unitPrimePolynomialsUpTo K ℓ,(r^P.natDegree)^2)*(1/2:ℝ)^(t-2) := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_unitPrime_reciprocal_square_le K ℓ) (by positivity)

variable {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

/-- The error is one joint discrepancy at cutoff floor(n/2), independent
of the number of possible prime factors. -/
theorem unit_factor_multiplicity_tail {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a)
    (n t : ℕ) (ht : 2 ≤ t) (i : I) :
    eventMass (vectorMass (fun _ : Fin n => p)) (fun a =>
      ∃ P ∈ normalizedFactors (monicPolynomial (R := ZMod (q i)) a),
        P.coeff 0 ≠ 0 ∧ 2*t ≤ (normalizedFactors (monicPolynomial (R := ZMod (q i)) a)).count P) ≤
      (3/4:ℝ)*(1/2:ℝ)^(t-2) + jointBoundedDiscrepancy q p n (n/2) := by
  let K := ZMod (q i)
  let S := unitPrimePolynomialsUpTo K (n/(2*t))
  let D : ↥S → K[X] := fun P => P.val^t
  have hP (P : ↥S) := (mem_unitPrimePolynomialsUpTo K (n/(2*t)) P.val).mp P.property
  have hD (P : ↥S) : (D P).Monic := (hP P).1.pow t
  have h0 (P : ↥S) : (D P).coeff 0 ≠ 0 := by
    change (P.val^t).coeff 0 ≠ 0
    rw [coeff_zero_eq_eval_zero,eval_pow,←coeff_zero_eq_eval_zero]
    exact pow_ne_zero _ (hP P).2.2.2
  have hd (P : ↥S) : (D P).natDegree ≤ n/2 := by
    change (P.val^t).natDegree ≤ n/2
    rw [natDegree_pow]
    have hh := Nat.mul_le_mul_left (2*t) (hP P).2.1
    have hn := Nat.mul_div_le n (2*t)
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    nlinarith
  have hinj : Function.Injective D := by
    intro P Q h
    exact Subtype.ext (monic_pow_injective (hP P).1 (hP Q).1 (by omega) h)
  have hcover (a : Fin n → Fin L)
      (ha : ∃ P ∈ normalizedFactors (monicPolynomial (R := K) a),
        P.coeff 0 ≠ 0 ∧ 2*t ≤ (normalizedFactors (monicPolynomial (R := K) a)).count P) :
      ∃ P : ↥S, D P ∣ monicPolynomial a := by
    obtain ⟨P,hmem,hconst,hcount⟩ := ha
    have hmon : P.Monic := ((Polynomial.mem_normalizedFactors_iff
      (monicPolynomial_monic (R := K) a).ne_zero).mp hmem).2.1
    have hirr := irreducible_of_normalized_factor P hmem
    have hprod : (normalizedFactors (monicPolynomial (R := K) a)).prod =
        monicPolynomial a := by
      simpa only [(monicPolynomial_monic (R := K) a).leadingCoeff, map_one, one_mul]
        using leadingCoeff_mul_prod_normalizedFactors (monicPolynomial (R := K) a)
    have hpow := Multiset.prod_dvd_prod_of_le
      (Multiset.le_count_iff_replicate_le.mp hcount)
    simp only [Multiset.prod_replicate, hprod] at hpow
    have hdeg : P.natDegree ≤ n/(2*t) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0<2*t)).mpr
      have hh := natDegree_le_of_dvd hpow (monicPolynomial_monic a).ne_zero
      rw [natDegree_pow,monicPolynomial_natDegree] at hh
      nlinarith
    refine ⟨⟨P,(mem_unitPrimePolynomialsUpTo K _ P).mpr ⟨hmon,hdeg,hirr,hconst⟩⟩,?_⟩
    exact (pow_dvd_pow P (by omega : t≤2*t)).trans hpow
  have hu := coordinate_divisor_union_mass_le q hp n (n/2) i D hD h0 hd hinj
  have hnorm : (∑ P : ↥S,(q i:ℝ)⁻¹^(D P).natDegree) ≤ (3/4:ℝ)*(1/2:ℝ)^(t-2) := by
    have hh := sum_unitPrime_reciprocal_power_le (K := K) (n/(2*t)) ht
    calc
      _ = ∑ P : ↥S,(q i:ℝ)⁻¹^(t*P.val.natDegree) := by
        simp only [D,natDegree_pow]
      _ = ∑ P ∈ S,(q i:ℝ)⁻¹^(t*P.natDegree) :=
        sum_coe_sort S (fun P => (q i:ℝ)⁻¹^(t*P.natDegree))
      _ ≤ _ := by simpa only [K,ZMod.card,S] using hh
  exact (eventMass_mono (vectorMass_nonneg (fun _ a => hp a)) hcover).trans
    (hu.trans (add_le_add hnorm le_rfl))

/-- The largest factor multiplicity, now including the possible factor X.
Only the displayed geometric terms and the actual averaged error occur. -/
theorem factor_multiplicity_tail {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a)
    (hs : ∑ a,p a=1) (n t : ℕ) (ht : 2 ≤ t) (htn : 2*t ≤ n) (i : I) :
    eventMass (vectorMass (fun _ : Fin n => p)) (fun a =>
      ∃ P ∈ normalizedFactors (monicPolynomial (R := ZMod (q i)) a),
        2*t ≤ (normalizedFactors (monicPolynomial (R := ZMod (q i)) a)).count P) ≤
      (3/4:ℝ)*(1/2:ℝ)^(t-2) + jointBoundedDiscrepancy q p n (n/2) +
        (zeroResidueMass (q i) p)^(2*t) := by
  let E := fun a : Fin n → Fin L =>
    ∃ P ∈ normalizedFactors (monicPolynomial (R := ZMod (q i)) a),
      2*t ≤ (normalizedFactors (monicPolynomial (R := ZMod (q i)) a)).count P
  let U := fun a : Fin n → Fin L =>
    ∃ P ∈ normalizedFactors (monicPolynomial (R := ZMod (q i)) a),
      P.coeff 0 ≠ 0 ∧ 2*t ≤ (normalizedFactors (monicPolynomial (R := ZMod (q i)) a)).count P
  let V := fun a : Fin n → Fin L =>
    (X : (ZMod (q i))[X])^(2*t) ∣ monicPolynomial a
  have hcover (a) (ha : E a) : U a ∨ V a := by
    obtain ⟨P,hP,hcount⟩ := ha
    by_cases h0 : P.coeff 0 ≠ 0
    · exact Or.inl ⟨P,hP,h0,hcount⟩
    · right
      have he : P=X := by
        by_contra hne
        exact h0 ((monic_irreducible_const_ne_zero_iff (ZMod (q i))
          ((Polynomial.mem_normalizedFactors_iff
            (monicPolynomial_monic (R := ZMod (q i)) a).ne_zero).mp hP).2.1
          (irreducible_of_normalized_factor P hP)).mpr hne)
      have hprod : (normalizedFactors (monicPolynomial (R := ZMod (q i)) a)).prod =
          monicPolynomial a := by
        simpa only [(monicPolynomial_monic (R := ZMod (q i)) a).leadingCoeff,
          map_one, one_mul] using leadingCoeff_mul_prod_normalizedFactors
            (monicPolynomial (R := ZMod (q i)) a)
      have hh := Multiset.prod_dvd_prod_of_le
        (Multiset.le_count_iff_replicate_le.mp hcount)
      simp only [Multiset.prod_replicate, hprod] at hh
      simpa only [he,V] using hh
  have hmass : eventMass (vectorMass (fun _ : Fin n => p)) E ≤
      eventMass (vectorMass (fun _ : Fin n => p)) U +
      eventMass (vectorMass (fun _ : Fin n => p)) V := by
    unfold eventMass
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro a _
    have ha := vectorMass_nonneg (fun _ x => hp x) a
    by_cases hE : E a
    · rw [if_pos hE]
      rcases hcover a hE with h | h
      · rw [if_pos h]; split <;> linarith
      · rw [if_pos h]; split <;> linarith
    · rw [if_neg hE]
      split <;> split <;> linarith
  exact hmass.trans (add_le_add (unit_factor_multiplicity_tail q hp n t ht i)
    (monicPolynomial_X_pow_mass (q i) p hs htn).le)

end TaylorGalois.RandomPolynomial
