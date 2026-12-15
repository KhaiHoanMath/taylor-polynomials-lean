import TaylorGalois.NumericalLossArithmetic
import TaylorGalois.NumericalLossLogBudget
import TaylorGalois.SharpBrunTitchmarsh.Interval

/-!
# The bottom eighth of the wider prime window

At the exact manuscript onset, the coefficient-two interval sieve bounds
the primes in an interval of width `kappa*n/8` by one third of the scale
`kappa*n/(phi(Q)*log n)`. The logarithmic denominator retains at least
three quarters of `log n`, so the coefficient is exactly
`2*(1/8)/(3/4) = 1/3`.

The final theorem applies to actual finite sets of primes in
`(6*kappa*n, (49/8)*kappa*n]`. It needs no prime-supply lower estimate.
-/

namespace TaylorGalois.Primes.NumericalLoss

/-- Any interval of one eighth of the wider window has a strict
one-third prime-count bound at the manuscript onset. -/
theorem eighth_interval_prime_card_lt (S : Finset ℕ)
    {n x kappa : ℝ} {Q r : ℕ}
    (hn : Real.exp 60 ≤ n) (hQ : 0 < Q) (hx : 0 ≤ x)
    (hQlog : (Q : ℝ) ≤ 5*Real.log n) (hkappa : 1/8 ≤ kappa)
    (hprime : ∀ p ∈ S, p.Prime)
    (hlower : ∀ p ∈ S, x < (p : ℝ))
    (hupper : ∀ p ∈ S, (p : ℝ) ≤ x+kappa*n/8)
    (hmod : ∀ p ∈ S, p ≡ r [MOD Q]) :
    (S.card : ℝ) < (1/3)*(kappa*n/((Q.totient : ℝ)*Real.log n)) := by
  have hn0 : 0 < n := (Real.exp_pos 60).trans_le hn
  have hlog : 60 ≤ Real.log n := (Real.le_log_iff_exp_le hn0).mpr hn
  have hlogpos : 0 < Real.log n := by linarith only [hlog]
  have hkpos : 0 < kappa := by linarith only [hkappa]
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hphi : (0 : ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hsqrt : (8 : ℝ) ≤ Real.sqrt n := by
    have hs := sqrt_ge_log_multiple hn
    linarith only [hs, hlog]
  have hratio_eq : (kappa*n/8)/(Q : ℝ) = kappa*n/((Q : ℝ)*8) := by ring
  have hratio : 15000 ≤ (kappa*n/8)/(Q : ℝ) := by
    rw [hratio_eq]
    exact block_interval_ratio hn hQR (by norm_num : (0 : ℝ) < 8)
      hQlog hsqrt hkappa
  have hbt := SharpBrunTitchmarsh.interval_progression_bound S x (kappa*n/8)
    Q r hQ hx hratio hprime hlower hupper hmod
  rw [hratio_eq] at hbt
  have hlogratio : 3*Real.log n/4 ≤ Real.log (kappa*n/((Q : ℝ)*8)) :=
    block_log_ratio_small hn hQR (by norm_num : (0 : ℝ) < 8)
      hQlog (by norm_num : (8 : ℝ) ≤ 10) hkappa
  have hbudget :
      2*(kappa*n/8)/((Q.totient : ℝ)*Real.log (kappa*n/((Q : ℝ)*8))) ≤
        (1/3)*(kappa*n/((Q.totient : ℝ)*Real.log n)) := by
    calc
      _ ≤ 2*(kappa*n/8)/((Q.totient : ℝ)*(3*Real.log n/4)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hlogratio hphi.le)
      _ = _ := by ring
  exact hbt.trans_le hbudget

/-- Removing the bottom eighth of the manuscript's wider window costs
strictly less than one third of its prime-supply scale. -/
theorem bottom_eighth_prime_card_lt (S : Finset ℕ)
    {n kappa : ℝ} {Q r : ℕ}
    (hn : Real.exp 60 ≤ n) (hQ : 0 < Q)
    (hQlog : (Q : ℝ) ≤ 5*Real.log n) (hkappa : 1/8 ≤ kappa)
    (hprime : ∀ p ∈ S, p.Prime)
    (hlower : ∀ p ∈ S, 6*kappa*n < (p : ℝ))
    (hupper : ∀ p ∈ S, (p : ℝ) ≤ (49/8)*kappa*n)
    (hmod : ∀ p ∈ S, p ≡ r [MOD Q]) :
    (S.card : ℝ) < (1/3)*(kappa*n/((Q.totient : ℝ)*Real.log n)) := by
  have hn0 : 0 < n := (Real.exp_pos 60).trans_le hn
  have hkpos : 0 < kappa := by linarith only [hkappa]
  apply eighth_interval_prime_card_lt S hn hQ (x := 6*kappa*n)
    (by positivity) hQlog hkappa hprime hlower ?_ hmod
  intro p hp
  calc
    (p : ℝ) ≤ (49/8)*kappa*n := hupper p hp
    _ = 6*kappa*n+kappa*n/8 := by ring

end TaylorGalois.Primes.NumericalLoss
