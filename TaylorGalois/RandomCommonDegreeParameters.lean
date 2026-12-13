import TaylorGalois.RandomCommonDegree
import TaylorGalois.RandomCommonDegreeOrder

/-!
# Explicit four-prime parameters for the common-degree sieve

The divisor cap is `ceil(ell^(18/25))`; the Brun order is
`ceil(12*(1+log ell))`. The main term decays as `ell^(-28/25)`.
The complete error coefficient grows at most polynomially, so it is
compatible with the already proved rapid averaged-discrepancy bound.
-/

noncomputable section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

/-- The common-degree degree budget also covers both smooth-regularity
estimates. -/
theorem smooth_regularity_budgets (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    smoothDegreeCap ℓ+ℓ ≤ smoothDegreeCap ℓ+2*commonDegreeSieveOrder ℓ*ℓ ∧
    2*ℓ*smoothMomentOrder ℓ ≤ smoothDegreeCap ℓ+2*commonDegreeSieveOrder ℓ*ℓ := by
  have hl : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast hℓ)
  have hv : 12*(1+Real.log ℓ) ≤ (commonDegreeSieveOrder ℓ : ℝ) := Nat.le_ceil _
  have hk : (smoothMomentOrder ℓ : ℝ) ≤ Real.log ℓ/200 := Nat.floor_le (by positivity)
  have hv1 : 1 ≤ commonDegreeSieveOrder ℓ := by
    exact_mod_cast (show (1 : ℝ) ≤ commonDegreeSieveOrder ℓ by linarith)
  have hkv : smoothMomentOrder ℓ ≤ commonDegreeSieveOrder ℓ := by
    exact_mod_cast (show (smoothMomentOrder ℓ : ℝ) ≤ commonDegreeSieveOrder ℓ by linarith)
  have hvell := Nat.mul_le_mul_right ℓ hv1
  have hkell := Nat.mul_le_mul_left (2*ℓ) hkv
  constructor <;> nlinarith

theorem commonDegree_four_main (q : Fin 4 → ℕ) [∀ i, Fact (q i).Prime]
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (2 : ℝ)^5*(smoothDivisorCap ℓ : ℝ)^4*jointPrimeEuler q ℓ ≤
      8192*(ℓ : ℝ)^(-28/25 : ℝ) := by
  have hx : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have he : jointPrimeEuler q ℓ ≤ (2/(ℓ : ℝ))^4 := by
    have hh := jointPrimeEuler_le q ℓ
    simp only [Fintype.card_fin] at hh
    exact hh.trans (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (by norm_num) hx (by linarith)) 4)
  calc
    _ ≤ (2 : ℝ)^5*(16*(ℓ : ℝ)^(72/25 : ℝ))*(2/(ℓ : ℝ))^4 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (smoothDivisorCap_four ℓ hℓ)
        (by norm_num)) he (jointPrimeEuler_nonneg q ℓ) (by positivity)
    _ = 8192*((ℓ : ℝ)^(72/25 : ℝ)*(ℓ : ℝ)^(-4 : ℝ)) := by
      rw [Real.rpow_neg (Nat.cast_nonneg ℓ)]
      norm_num only [Real.rpow_ofNat]
      rw [div_pow]
      ring
    _ = _ := by
      rw [← Real.rpow_add hx]
      norm_num

theorem commonDegree_four_error (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (2*commonDegreeSieveOrder ℓ+1 : ℝ)*(smoothDivisorCap ℓ : ℝ)^8*
        2^(2*commonDegreeSieveOrder ℓ) ≤
      (6912*Real.exp 26)*(ℓ : ℝ)^31 := by
  calc
    _ ≤ (27*ℓ)*(256*(ℓ : ℝ)^6)*(Real.exp 26*(ℓ : ℝ)^24) := by
      apply mul_le_mul
      · exact mul_le_mul (commonDegreeSieveOrder_size ℓ hℓ)
          (smoothDivisorCap_eight ℓ hℓ) (by positivity) (by positivity)
      · exact commonDegreeSieveOrder_power ℓ hℓ
      · positivity
      · positivity
    _ = _ := by ring

/-- Explicit polynomial main and error terms for the actual four-prime
regular common-degree event. The remaining hypotheses are only degree
budgets; the harmonic order is supplied here. -/
theorem regularCommonDegree_four_power_bound {L : ℕ} (q : Fin 4 → ℕ)
    [∀ i, Fact (q i).Prime] {p : Fin L → ℝ} (hp : ∀ x, 0 ≤ p x)
    (n m ℓ s : ℕ) (k : Fin 4 → ℕ) (hℓ : 1 ≤ ℓ)
    (hk : ∀ i, s+2*commonDegreeSieveOrder ℓ*ℓ ≤ k i)
    (hm : ∀ i, s+k i+2*commonDegreeSieveOrder ℓ*ℓ ≤ m) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (regularCommonDegreeEvent q ℓ s (smoothDivisorCap ℓ) k) ≤
      8192*(ℓ : ℝ)^(-28/25 : ℝ)+
        (6912*Real.exp 26)*(ℓ : ℝ)^31*jointBoundedDiscrepancy q p n m := by
  have hh := regularCommonDegree_mass_le q hp n m ℓ s (smoothDivisorCap ℓ)
    (commonDegreeSieveOrder ℓ) k hk hm (by
      norm_num only [Fintype.card_fin]
      exact commonDegreeSieveOrder_harmonic ℓ)
  simp only [Fintype.card_fin] at hh
  exact hh.trans (add_le_add (commonDegree_four_main q ℓ hℓ)
    (mul_le_mul_of_nonneg_right (commonDegree_four_error ℓ hℓ)
      (jointBoundedDiscrepancy_nonneg q p n m)))

end TaylorGalois.RandomPolynomial
