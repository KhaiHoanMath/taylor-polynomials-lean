import TaylorGalois.NumericalLossSieveCore
import TaylorGalois.PrimeSupplyThreshold

/-!
# The exact smaller-block prime loss at the manuscript onset

The coefficient-two progression sieve, the explicit interval-to-modulus
ratio, and the logarithmic denominator margin give the strict two-thirds
loss bound. The final theorem concerns actual finite sets of primes whose
associated reciprocal-row indices are divisible by a small prime.
Coprimality and the lifted progression are deduced from those indices.
No lower estimate for prime supply is assumed in this module.
-/

noncomputable section
namespace TaylorGalois.Primes.NumericalLoss
open Finset Nat
open scoped Classical

/-- The analytic consequences of the exact manuscript threshold.
They do not use any prime-distribution theorem. -/
theorem threshold_log_bounds (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {b n : ℕ} {C : ℝ} (hn : PrimeSupply.threshold F a b C ≤ n) :
    Real.exp 60 ≤ (n : ℝ) ∧ (PrimeSupply.modulus b : ℝ) ≤ 5*Real.log n := by
  rw [PrimeSupply.threshold, Nat.ceil_le, max_le_iff] at hn
  have he := hn.1
  have hn0 : (0 : ℝ) < n := (Real.exp_pos _).trans_le he
  have hl : max 60 ((PrimeSupply.modulus b : ℝ)/5) ≤ Real.log n :=
    (Real.le_log_iff_exp_le hn0).mpr he
  refine ⟨(Real.exp_le_exp.mpr (le_max_left _ _)).trans he, ?_⟩
  have h := (le_max_right 60 ((PrimeSupply.modulus b : ℝ)/5)).trans hl
  linarith

/-- The manuscript's actual wider interval has the exact smaller-block
loss, from its stated threshold, for every small prime index divisor.
This is a prime-count upper bound; the total prime-supply lower bound
remains a separate input to the complete numerical corollary. -/
theorem index_divisor_loss_at_threshold
    (F : Type*) [Field F] [NumberField F] (S : Finset ℕ)
    {a : ℤ} {b c n ell r : ℕ} {C : ℝ}
    (hb : 2 ≤ b) (hc : 0 < c) (hc2 : c ≤ 2)
    (hn : PrimeSupply.threshold F a b C ≤ n)
    (hell : ell.Prime) (hell5 : 5 ≤ ell) (hellsqrt : (ell : ℝ) ≤ Real.sqrt n)
    (hprime : ∀ p ∈ S, p.Prime)
    (hlower : ∀ p ∈ S, 6*((b : ℝ)/(8*c))*n < (p : ℝ))
    (hupper : ∀ p ∈ S, (p : ℝ) ≤ 7*((b : ℝ)/(8*c))*n)
    (hmod : ∀ p ∈ S, p ≡ r [MOD PrimeSupply.modulus b])
    (hindex : ∀ p ∈ S, ∃ j : ℕ,
      a+b*(j : ℤ) = (c : ℤ)*p ∧ j.Coprime (PrimeSupply.modulus b) ∧ ell ∣ j) :
    (S.card : ℝ) < (2/3)*(((b : ℝ)/(8*c))*n /
      ((Nat.totient (PrimeSupply.modulus b) : ℝ)*Real.log n)) := by
  obtain ⟨hnexp, hQlog⟩ := threshold_log_bounds F hn
  have hQ : 0 < PrimeSupply.modulus b :=
    lt_of_lt_of_le (by omega) (PrimeSupply.le_modulus hb)
  have hcQ : c ∣ PrimeSupply.modulus b := by
    have hc_cases : c=1 ∨ c=2 := by omega
    rcases hc_cases with rfl | rfl
    · exact one_dvd _
    · exact dvd_trans (by decide : 2 ∣ 6) (Nat.dvd_lcm_right _ _)
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hk : (1/8 : ℝ) ≤ (b : ℝ)/(8*c) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 8*c)).mpr
    have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
    have hcR2 : (c : ℝ) ≤ 2 := by exact_mod_cast hc2
    nlinarith
  apply index_divisor_prime_card_lt S hnexp hQ hell hell5 hcQ
    (x := 6*((b : ℝ)/(8*c))*n) (by positivity) hQlog hellsqrt hk hprime hlower
  · intro p hp
    have h := hupper p hp
    nlinarith
  · exact hmod
  · exact hindex

end TaylorGalois.Primes.NumericalLoss
