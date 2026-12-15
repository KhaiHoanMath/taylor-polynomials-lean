import TaylorGalois.NumericalLossArithmetic
import TaylorGalois.NumericalLossLogBudget
import TaylorGalois.SharpBrunTitchmarsh.Interval

/-!
# Actual smaller-block counts from the proved interval sieve

The coefficient-two progression sieve, the explicit interval-to-modulus
ratio and the logarithmic denominator margin give the strict two-thirds
loss. Coprimality and the lifted progression are deduced from actual
reciprocal-row indices. No prime lower estimate is assumed.
-/

noncomputable section
namespace TaylorGalois.Primes.NumericalLoss
open Finset Nat
open scoped Classical

/-- The exact two-thirds loss for actual primes in one class modulo
`Q*ell`, with every numerical sieve input discharged. -/
theorem progression_prime_card_lt (S : Finset ℕ) {n x kappa : ℝ} {Q ell r : ℕ}
    (hn : Real.exp 60 ≤ n) (hQ : 0 < Q) (hell : ell.Prime) (hell5 : 5 ≤ ell)
    (hcop : Q.Coprime ell) (hx : 0 ≤ x)
    (hQlog : (Q : ℝ) ≤ 5*Real.log n) (hellsqrt : (ell : ℝ) ≤ Real.sqrt n)
    (hkappa : 1/8 ≤ kappa)
    (hprime : ∀ p ∈ S, p.Prime) (hlower : ∀ p ∈ S, x < (p : ℝ))
    (hupper : ∀ p ∈ S, (p : ℝ) ≤ x+kappa*n)
    (hmod : ∀ p ∈ S, p ≡ r [MOD Q*ell]) :
    (S.card : ℝ) < (2/3)*(kappa*n/((Q.totient : ℝ)*Real.log n)) := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hellR : (0 : ℝ) < ell := by exact_mod_cast hell.pos
  have hratio : 15000 ≤ kappa*n/(Q*ell : ℕ) := by
    simpa only [Nat.cast_mul] using
      block_interval_ratio hn hQR hellR hQlog hellsqrt hkappa
  have hbt := SharpBrunTitchmarsh.interval_progression_bound S x (kappa*n)
    (Q*ell) r (Nat.mul_pos hQ hell.pos) hx hratio hprime hlower hupper hmod
  rw [Nat.totient_mul hcop, Nat.totient_prime hell, Nat.cast_mul,
    Nat.cast_sub hell.one_le, Nat.cast_one, Nat.cast_mul] at hbt
  have hphi : (0 : ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hbudget := block_brun_titchmarsh_budget hn hQR
    (by exact_mod_cast hell5) hQlog hellsqrt hkappa hphi
  exact hbt.trans_le (by simpa only [mul_assoc] using hbudget)

private theorem index_same_residue {a : ℤ} {b c Q ell p p' j j' : ℕ}
    (hcQ : c ∣ Q) (hcop : ell.Coprime Q)
    (hp : a+b*(j : ℤ) = (c : ℤ)*p) (hj : ell ∣ j)
    (hp' : a+b*(j' : ℤ) = (c : ℤ)*p') (hj' : ell ∣ j') :
    p ≡ p' [MOD ell] := by
  apply Nat.ModEq.cancel_left_of_coprime (hcop.of_dvd_right hcQ).gcd_eq_one
  rw [Nat.modEq_iff_dvd, Nat.cast_mul, Nat.cast_mul, ← hp, ← hp',
    add_sub_add_left_eq_sub, ← mul_sub]
  have hjZ : (ell : ℤ) ∣ (j : ℤ) := by exact_mod_cast hj
  have hjZ' : (ell : ℤ) ∣ (j' : ℤ) := by exact_mod_cast hj'
  exact _root_.dvd_mul_of_dvd_right (_root_.dvd_sub hjZ' hjZ) (b : ℤ)

/-- A nonempty discarded set determines its lifted
progression: coprimality with `ell` is forced by an actual index. -/
theorem index_divisor_prime_card_lt (S : Finset ℕ)
    {a : ℤ} {b c Q ell r : ℕ} {n x kappa : ℝ}
    (hn : Real.exp 60 ≤ n) (hQ : 0 < Q) (hell : ell.Prime) (hell5 : 5 ≤ ell)
    (hcQ : c ∣ Q) (hx : 0 ≤ x)
    (hQlog : (Q : ℝ) ≤ 5*Real.log n) (hellsqrt : (ell : ℝ) ≤ Real.sqrt n)
    (hkappa : 1/8 ≤ kappa)
    (hprime : ∀ p ∈ S, p.Prime) (hlower : ∀ p ∈ S, x < (p : ℝ))
    (hupper : ∀ p ∈ S, (p : ℝ) ≤ x+kappa*n)
    (hmod : ∀ p ∈ S, p ≡ r [MOD Q])
    (hindex : ∀ p ∈ S, ∃ j : ℕ,
      a+b*(j : ℤ) = (c : ℤ)*p ∧ j.Coprime Q ∧ ell ∣ j) :
    (S.card : ℝ) < (2/3)*(kappa*n/((Q.totient : ℝ)*Real.log n)) := by
  rcases S.eq_empty_or_nonempty with hS | ⟨p0, hp0⟩
  · rw [hS, card_empty, Nat.cast_zero]
    have hn0 : 0 < n := (Real.exp_pos 60).trans_le hn
    have ht : 60 ≤ Real.log n := (Real.le_log_iff_exp_le hn0).mpr hn
    have htpos : 0 < Real.log n := by linarith
    have hkpos : 0 < kappa := by linarith
    have hphi : (0 : ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
    positivity
  · obtain ⟨j0, hj0, hjcop, hjdiv⟩ := hindex p0 hp0
    have hcop : ell.Coprime Q := Nat.Coprime.of_dvd_left hjdiv hjcop
    apply progression_prime_card_lt S hn hQ hell hell5 hcop.symm hx hQlog
      hellsqrt hkappa hprime hlower hupper (r := p0)
    intro p hp
    obtain ⟨j, hj, _, hdiv⟩ := hindex p hp
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop.symm]
    exact ⟨(hmod p hp).trans (hmod p0 hp0).symm,
      index_same_residue hcQ hcop hj hdiv hj0 hjdiv⟩

end TaylorGalois.Primes.NumericalLoss
