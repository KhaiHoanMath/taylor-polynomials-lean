import TaylorGalois.RandomSelectedFactorTail
import TaylorGalois.RandomSelectedPrimeMean

/-!
# Lower tails for multiplicity-counted selected factor degrees

The statistic counts every irreducible factor with its multiplicity. It
includes the factor X, if present, while the sieve safely uses only factors
with nonzero constant coefficient. The result is uniform in an arbitrary
predicate selecting the degrees.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators Classical

def selectedFactorCount {K : Type*} [Field K] (f : K[X])
    (ℓ : ℕ) (D : ℕ → Prop) : ℕ :=
  ((normalizedFactors f).filter (fun P => P.natDegree ≤ ℓ ∧ D P.natDegree)).card

theorem selected_prime_divisor_count_le (K : Type*) [Field K] [Fintype K]
    {f : K[X]} (hf : f.Monic) (ℓ : ℕ) (D : ℕ → Prop) :
    (((univ : Finset (unitPrimePolynomialsUpTo K ℓ)).filter
      (fun P => D P.val.natDegree ∧ P.val ∣ f)).card) ≤ selectedFactorCount f ℓ D := by
  let s := (univ : Finset (unitPrimePolynomialsUpTo K ℓ)).filter
    (fun P => D P.val.natDegree ∧ P.val ∣ f)
  have hsub : s.image Subtype.val ⊆
      ((normalizedFactors f).filter (fun P => P.natDegree ≤ ℓ ∧ D P.natDegree)).toFinset := by
    intro P hP
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hP
    have hQ' := (mem_filter.mp hQ).2
    have hprop := (mem_unitPrimePolynomialsUpTo K ℓ Q.val).mp Q.property
    simp only [Multiset.mem_toFinset, Multiset.mem_filter]
    exact ⟨(Polynomial.mem_normalizedFactors_iff hf.ne_zero).mpr
      ⟨hprop.2.2.1, hprop.1, hQ'.2⟩, hprop.2.1, hQ'.1⟩
  have hc := card_le_card hsub
  rw [card_image_of_injective _ Subtype.val_injective] at hc
  exact hc.trans (Multiset.toFinset_card_le _)

theorem selectedDegreeMean_le_harmonic (ℓ : ℕ) (D : ℕ → Prop) :
    selectedDegreeMean ℓ D ≤ (harmonic ℓ : ℝ) := by
  simp only [selectedDegreeMean, harmonic_eq_sum_Icc,
    Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  apply sum_le_sum
  intro d _
  split
  · simp [one_div]
  · positivity

theorem selectedPrimeMean_le_log (K : Type*) [Field K] [Fintype K]
    (ℓ : ℕ) (D : ℕ → Prop) :
    selectedPrimeMean K ℓ D ≤ 1 + Real.log ℓ :=
  (selectedPrimeMean_le_degreeMean K ℓ D).trans
    ((selectedDegreeMean_le_harmonic ℓ D).trans (harmonic_le_one_add_log ℓ))

variable {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

theorem coordinate_selected_factor_lower_tail {p : Fin L → ℝ}
    (hp : ∀ a, 0 ≤ p a) (n m ℓ v : ℕ) (i : I) (D : ℕ → Prop)
    (hm : (2 * v) * ℓ ≤ m)
    (hv : 3 * selectedPrimeMean (ZMod (q i)) ℓ D ≤ 2 * v + 1) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => (selectedFactorCount (monicPolynomial (R := ZMod (q i)) a) ℓ D : ℝ) ≤
        selectedPrimeMean (ZMod (q i)) ℓ D / 4) ≤
      2 * Real.exp (-selectedPrimeMean (ZMod (q i)) ℓ D / 4) +
        Real.exp (selectedPrimeMean (ZMod (q i)) ℓ D / 4) *
          (2 * v + 1 : ℕ) * jointBoundedDiscrepancy q p n m := by
  let S := unitPrimePolynomialsUpTo (ZMod (q i)) ℓ
  let F : S → ∀ j, (ZMod (q j))[X] := fun P => primeAtom q ℓ ⟨i, P⟩
  let s : Finset S := univ.filter (fun P => D P.val.natDegree)
  have hF (P : S) (j : I) : (F P j).Monic := primeAtom_monic q ℓ ⟨i, P⟩ j
  have hF0 (P : S) (j : I) : (F P j).coeff 0 ≠ 0 :=
    primeAtom_const_ne_zero q ℓ ⟨i, P⟩ j
  have hc : Pairwise fun P Q : S => ∀ j, IsCoprime (F P j) (F Q j) := by
    intro P Q hpq
    apply primeAtom_coprime q ℓ
    intro he
    exact hpq (eq_of_heq (Sigma.mk.inj he).2)
  have hn (P : S) : ∃ j, 0 < (F P j).natDegree := primeAtom_nonconstant q ℓ ⟨i, P⟩
  have hd (P : S) (j : I) : (F P j).natDegree ≤ ℓ := primeAtom_degree_le q ℓ ⟨i, P⟩ j
  have hmean : (∑ P ∈ s, (degreeNorm q (fun j => (F P j).natDegree))⁻¹) =
      selectedPrimeMean (ZMod (q i)) ℓ D := by
    rw [show s = univ.filter (fun P => D P.val.natDegree) from rfl, sum_filter]
    calc
      _ = ∑ P : S, if D P.val.natDegree then (q i : ℝ)⁻¹ ^ P.val.natDegree else 0 := by
        apply sum_congr rfl
        intro P _
        dsimp only [F]
        rw [primeAtom_degreeNorm, inv_pow]
      _ = _ := by
        simpa only [selectedPrimeMean, ZMod.card, S] using
          (sum_coe_sort S (fun P : (ZMod (q i))[X] =>
            if D P.natDegree then (q i : ℝ)⁻¹ ^ P.natDegree else 0))
  have hdiv (P : S) (a : Fin n → Fin L) :
      (∀ j, F P j ∣ monicPolynomial a) ↔
        P.val ∣ monicPolynomial (R := ZMod (q i)) a := by
    constructor
    · intro h
      simpa only [F, primeAtom, Pi.mulSingle_eq_same] using h i
    · intro h j
      by_cases hji : j = i
      · subst j
        simpa only [F, primeAtom, Pi.mulSingle_eq_same] using h
      · simp [F, primeAtom, Pi.mulSingle_eq_of_ne hji]
  have hcount (a : Fin n → Fin L) :
      (s.filter (fun P => ∀ j, F P j ∣ monicPolynomial a)).card ≤
        selectedFactorCount (monicPolynomial (R := ZMod (q i)) a) ℓ D := by
    have he : s.filter (fun P => ∀ j, F P j ∣ monicPolynomial a) =
        univ.filter (fun P : S => D P.val.natDegree ∧
          P.val ∣ monicPolynomial (R := ZMod (q i)) a) := by
      ext P
      simp only [s, mem_filter, mem_univ, true_and, hdiv]
    rw [he]
    exact selected_prime_divisor_count_le _ (monicPolynomial_monic a) ℓ D
  have horder : 3 * (∑ P ∈ s, (degreeNorm q (fun j => (F P j).natDegree))⁻¹) ≤
      2 * v + 1 := by rwa [hmean]
  have hb := polynomial_selected_factor_lower_tail q hp n m ℓ v F hF hF0 hc hn hd hm s horder
  rw [hmean] at hb
  apply le_trans (eventMass_mono (vectorMass_nonneg (fun _ a => hp a)) ?_) hb
  intro a ha
  exact (show ((s.filter (fun P => ∀ j, F P j ∣ monicPolynomial a)).card : ℝ) ≤
    selectedFactorCount (monicPolynomial (R := ZMod (q i)) a) ℓ D by
      exact_mod_cast hcount a).trans ha

/-- A uniform lower tail centered at the harmonic mean of the selected
degrees. Multiplicity and the possible zero-root factor are both retained.
The final error is the actual joint discrepancy, not a concentration premise. -/
theorem coordinate_selected_additive_lower_tail {p : Fin L → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (n m ℓ v : ℕ) (i : I) (D : ℕ → Prop)
    (hm : (2 * v) * ℓ ≤ m) (hv : 3 * (1 + Real.log ℓ) ≤ 2 * v + 1) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => (selectedFactorCount (monicPolynomial (R := ZMod (q i)) a) ℓ D : ℝ) ≤
        selectedDegreeMean ℓ D / 8) ≤
      2 * Real.exp (1 - selectedDegreeMean ℓ D / 8) +
        Real.exp ((1 + Real.log ℓ) / 4) *
          (2 * v + 1 : ℕ) * jointBoundedDiscrepancy q p n m := by
  let H := selectedDegreeMean ℓ D
  let S := selectedPrimeMean (ZMod (q i)) ℓ D
  have hS : S ≤ 1 + Real.log ℓ := selectedPrimeMean_le_log _ ℓ D
  have hHS : H ≤ S + 4 := selectedDegreeMean_le_prime_add_four _ ℓ D
  have hH : 0 ≤ H := selectedDegreeMean_nonneg ℓ D
  have hΔ := jointBoundedDiscrepancy_nonneg q p n m
  by_cases hlarge : 8 ≤ H
  · have horder : 3 * S ≤ 2 * v + 1 := by linarith
    have hb := coordinate_selected_factor_lower_tail q hp n m ℓ v i D hm horder
    have hevent : eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => (selectedFactorCount (monicPolynomial (R := ZMod (q i)) a) ℓ D : ℝ) ≤ H / 8) ≤
        eventMass (vectorMass (fun _ : Fin n => p))
          (fun a => (selectedFactorCount (monicPolynomial (R := ZMod (q i)) a) ℓ D : ℝ) ≤ S / 4) := by
      apply eventMass_mono (vectorMass_nonneg (fun _ a => hp a))
      intro a ha
      linarith
    apply (hevent.trans hb).trans
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (show -S / 4 ≤ 1 - H / 8 by linarith only [hHS, hH]))
        (by norm_num)
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (show S / 4 ≤ (1 + Real.log ℓ) / 4 by linarith only [hS]))
          (Nat.cast_nonneg _)) hΔ
  · have hmass : eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => (selectedFactorCount (monicPolynomial (R := ZMod (q i)) a) ℓ D : ℝ) ≤ H / 8) ≤ 1 := by
      calc
        _ ≤ ∑ a : Fin n → Fin L, vectorMass (fun _ => p) a := by
          apply sum_le_sum
          intro a _
          split
          · exact le_rfl
          · exact vectorMass_nonneg (fun _ j => hp j) a
        _ = 1 := by
          convert (vectorMass_sum (p := fun _ : Fin n => p) (fun _ => hs)) using 1 <;> congr
          exact Subsingleton.elim _ _
    have hexp : 1 ≤ Real.exp (1 - H / 8) := Real.one_le_exp_iff.mpr (by linarith)
    have herr : 0 ≤ Real.exp ((1 + Real.log ℓ) / 4) *
        (2 * v + 1 : ℕ) * jointBoundedDiscrepancy q p n m :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)) hΔ
    exact hmass.trans (by change 1 ≤ 2 * Real.exp (1 - H / 8) + _; linarith only [hexp, herr])

end TaylorGalois.RandomPolynomial
