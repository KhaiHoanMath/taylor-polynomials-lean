import TaylorGalois.RandomAdditiveUniform
import TaylorGalois.RandomSublinearDiscrepancy

/-!
# An unconditional selected additive-statistic supplier

For every strictly positive law satisfying the manuscript Fourier test,
the actual reductions at the four primes satisfy a uniform exponential
lower tail. The onset is common to all cutoffs m ≤ n / log n, all reduction
coordinates, and all predicates selecting degrees. Factors are counted
with multiplicity. No concentration or partition-anatomy premise remains.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset Filter
open scoped BigOperators Classical Topology

/-- The selected additive lower-tail condition, derived from the actual
coefficient law and its Fourier test. All finite choices share one onset. -/
theorem positive_law_fourPrime_selected_additive_concentration {L : ℕ}
    (q : Fin 4 → ℕ) [∀ i, Fact (q i).Prime]
    (hc : Pairwise fun i j => (q i).Coprime (q j)) (hprod : ∏ i, q i = 210)
    (hL : 2 ≤ L) {p : Fin L → ℝ} (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1)
    (h : Fourier26.FourierTest p) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) / Real.log n →
      ∀ (i : Fin 4) (D : ℕ → Prop),
        eventMass (vectorMass (fun _ : Fin n => p))
          (fun a => (selectedFactorCount (monicPolynomial (R := ZMod (q i)) a) m D : ℝ) ≤
            selectedDegreeMean m D / 16) ≤
          3 * Real.exp (5 - selectedDegreeMean m D / 16) := by
  have hrapid := positive_law_fourPrime_linear_discrepancy_rapid q hc hprod hL hp hs h 4
  filter_upwards [hrapid.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    eventually_ge_atTop 15] with n herr hn m hm i D
  have hn15 : (15 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn15]
  have hlog : 1 ≤ Real.log n := (Real.le_log_iff_exp_le hn0).mpr
    (Real.exp_one_lt_three.le.trans (by linarith only [hn15]))
  have hfinite := coordinate_selected_additive_uniform q (fun a => (hp a).le) hs hn hlog hm i D
  have herror : (n : ℝ)^3 * jointBoundedDiscrepancy q p n (n/2) ≤ 1/(n : ℝ) := by
    apply (le_div_iff₀ hn0).mpr
    calc
      _ = (n : ℝ)^4 * jointBoundedDiscrepancy q p n (n/2) := by ring
      _ ≤ (n : ℝ)^4 * jointBoundedDiscrepancy q p n (n/2+n/2000) :=
        mul_le_mul_of_nonneg_left (jointBoundedDiscrepancy_mono q p n (by omega))
          (pow_nonneg hn0.le _)
      _ ≤ 1 := herr
  have hmn : m ≤ n := by
    exact_mod_cast hm.trans (div_le_self hn0.le hlog)
  have hmean : selectedDegreeMean m D ≤ 1 + Real.log n := by
    apply le_trans (show selectedDegreeMean m D ≤ selectedDegreeMean n D from ?_)
      ((selectedDegreeMean_le_harmonic n D).trans (harmonic_le_one_add_log n))
    apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hmn)
    intro d _ _
    split <;> positivity
  have hsmall : 1/(n : ℝ) ≤ Real.exp (5-selectedDegreeMean m D/16) := by
    calc
      _ = Real.exp (-Real.log n) := by rw [Real.exp_neg, Real.exp_log hn0, one_div]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hmean,hlog])
  linarith only [hfinite,herror.trans hsmall]

/-- Standard exponential form with explicit constants t=κ=1/16 and
C=3 exp(5). This is uniform in every zero-one degree selection. -/
theorem positive_law_fourPrime_selected_additive_bound {L : ℕ}
    (q : Fin 4 → ℕ) [∀ i, Fact (q i).Prime]
    (hc : Pairwise fun i j => (q i).Coprime (q j)) (hprod : ∏ i, q i = 210)
    (hL : 2 ≤ L) {p : Fin L → ℝ} (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1)
    (h : Fourier26.FourierTest p) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) / Real.log n →
      ∀ (i : Fin 4) (D : ℕ → Prop),
        eventMass (vectorMass (fun _ : Fin n => p))
          (fun a => (selectedFactorCount (monicPolynomial (R := ZMod (q i)) a) m D : ℝ) ≤
            selectedDegreeMean m D / 16) ≤
          (3 * Real.exp 5) * Real.exp (-selectedDegreeMean m D / 16) := by
  filter_upwards [positive_law_fourPrime_selected_additive_concentration q hc hprod hL hp hs h]
    with n hn m hm i D
  convert hn m hm i D using 1
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

end TaylorGalois.RandomPolynomial
