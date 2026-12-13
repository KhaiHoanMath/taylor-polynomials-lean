import TaylorGalois.RandomFareySeparation
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Reciprocal-series numerators of polynomial recurrences

A sequence satisfying the recurrence of a monic polynomial has a unique
proper rational generating function with that denominator. This is the
algebraic input that turns quotient-character phases into polynomial Farey
coefficients; it does not assume a probability or discrepancy estimate.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped PowerSeries Classical
variable {K : Type*} [Field K]

/-- Reverse the initial part of the denominator times the generating series. -/
def recurrenceNumerator (d : ℕ) (H : K[X]) (u : ℕ → K) : K[X] :=
  (X * PowerSeries.trunc d ((H.reflect d : K⟦X⟧) * PowerSeries.mk u)).reflect d

/-- The resulting numerator is proper, even when the denominator degree is zero. -/
theorem recurrenceNumerator_degree (d : ℕ) (H : K[X]) (u : ℕ → K) :
    (recurrenceNumerator d H u).degree < d := by
  rw [degree_lt_iff_coeff_zero]
  intro n hn
  simp only [recurrenceNumerator,coeff_reflect]
  by_cases hnd : n ≤ d
  · have hn' : n = d := Nat.le_antisymm hnd hn
    subst n
    simp [revAt_le le_rfl]
  · rw [revAt_eq_self_of_lt (by omega : d < n)]
    have hn0 : 0 < n := by omega
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
    rw [coeff_X_mul,PowerSeries.coeff_trunc,if_neg (by omega)]

/-- The recurrence kills all high coefficients after multiplication by the reflected denominator. -/
theorem reflected_mul_series_coeff_zero {d : ℕ} {H : K[X]} (hH : H.natDegree ≤ d)
    (u : ℕ → K)
    (hu : ∀ m, ∑ i ∈ range (d+1), H.coeff i * u (m+i) = 0)
    {n : ℕ} (hn : d ≤ n) :
    PowerSeries.coeff n ((H.reflect d : K⟦X⟧) * PowerSeries.mk u) = 0 := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Polynomial.coeff_coe,PowerSeries.coeff_mk,coeff_reflect]
  calc
    (∑ a ∈ range (n+1), H.coeff (revAt d a) * u (n-a)) =
        ∑ a ∈ range (d+1), H.coeff (revAt d a) * u (n-a) := by
      symm
      apply sum_subset (range_mono (by omega))
      intro a _ ha
      have ha' : d < a := by simp only [mem_range] at ha; omega
      rw [revAt_eq_self_of_lt ha',coeff_eq_zero_of_natDegree_lt (hH.trans_lt ha'),zero_mul]
    _ = ∑ i ∈ range (d+1), H.coeff (revAt d (d-i)) * u (n-(d-i)) := by
      simpa only [Nat.add_sub_cancel] using
        (sum_range_reflect (fun a => H.coeff (revAt d a) * u (n-a)) (d+1)).symm
    _ = ∑ i ∈ range (d+1), H.coeff i * u ((n-d)+i) := by
      apply sum_congr rfl
      intro i hi
      have hi' : i ≤ d := by simpa only [mem_range,Nat.lt_succ_iff] using hi
      rw [revAt_le (Nat.sub_le ..),Nat.sub_sub_self hi']
      congr 2
      omega
    _ = 0 := hu (n-d)

/-- The numerator construction gives the full reciprocal expansion, not merely a truncation. -/
theorem recurrenceNumerator_series {d : ℕ} {H : K[X]}
    (hH : H.Monic) (hd : H.natDegree = d) (u : ℕ → K)
    (hu : ∀ m, ∑ i ∈ range (d+1), H.coeff i * u (m+i) = 0) :
    reciprocalSeries d (recurrenceNumerator d H u) H =
      PowerSeries.X * PowerSeries.mk u := by
  have htr : (PowerSeries.trunc d ((H.reflect d : K⟦X⟧) * PowerSeries.mk u) : K⟦X⟧) =
      (H.reflect d : K⟦X⟧) * PowerSeries.mk u := by
    ext n
    rw [Polynomial.coeff_coe,PowerSeries.coeff_trunc]
    split_ifs with hn
    · rfl
    · exact (reflected_mul_series_coeff_zero hd.le u hu (Nat.le_of_not_gt hn)).symm
  have hc : PowerSeries.constantCoeff (H.reflect d : K⟦X⟧) = 1 := by
    simp only [Polynomial.constantCoeff_coe,coeff_reflect,revAt_zero,← hd]
    exact hH.coeff_natDegree
  simp only [reciprocalSeries,recurrenceNumerator,reflect_reflect,Polynomial.coe_mul,
    Polynomial.coe_X,htr]
  calc
    _ = (PowerSeries.X * PowerSeries.mk u) *
        ((H.reflect d : K⟦X⟧) * (H.reflect d : K⟦X⟧)⁻¹) := by ring
    _ = _ := by rw [PowerSeries.mul_inv_cancel _ (by rw [hc]; exact one_ne_zero),mul_one]

/-- Every recurrence coefficient is the corresponding positive-degree reciprocal coefficient. -/
theorem recurrenceNumerator_coeff {d : ℕ} {H : K[X]}
    (hH : H.Monic) (hd : H.natDegree = d) (u : ℕ → K)
    (hu : ∀ m, ∑ i ∈ range (d+1), H.coeff i * u (m+i) = 0) (j : ℕ) :
    PowerSeries.coeff (j+1) (reciprocalSeries d (recurrenceNumerator d H u) H) = u j := by
  rw [recurrenceNumerator_series hH hd u hu]
  simpa only [pow_one,PowerSeries.coeff_mk] using
    (PowerSeries.coeff_X_pow_mul (PowerSeries.mk u) 1 j)

end TaylorGalois.RandomPolynomial
