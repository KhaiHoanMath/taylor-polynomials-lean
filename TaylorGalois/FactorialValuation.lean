import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-! # Prime-adic factorial arithmetic for the full Newton chain -/

namespace TaylorGalois.Factorial
open Nat
variable {p : ℕ} [Fact p.Prime]

/-- Legendre's recurrence in quotient form. -/
theorem factorial_valuation_div (j : ℕ) :
    padicValNat p j.factorial = padicValNat p (j / p).factorial + j / p := by
  rw [← padicValNat_factorial_mul, padicValNat_mul_div_factorial]

/-- Factorial valuations increase with the index. -/
theorem factorial_valuation_mono {i j : ℕ} (h : i ≤ j) :
    padicValNat p i.factorial ≤ padicValNat p j.factorial := by
  apply (padicValNat_dvd_iff_le (Nat.factorial_ne_zero j)).mp
  exact dvd_trans pow_padicValNat_dvd (Nat.factorial_dvd_factorial h)

/-- Splitting off a block whose length is a power of the residue prime. -/
theorem factorial_valuation_power_add (r m s : ℕ) (hs : s < p^r) :
    padicValNat p (p^r*m+s).factorial =
      m * padicValNat p (p^r).factorial + padicValNat p m.factorial +
        padicValNat p s.factorial := by
  induction r generalizing m s with
  | zero =>
    have hs0 : s=0 := by simpa using hs
    simp [hs0]
  | succ r ih =>
    have hp := (Fact.out : p.Prime).pos
    have hsd : s/p < p^r := by
      apply (Nat.div_lt_iff_lt_mul hp).mpr
      simpa [pow_succ, Nat.mul_comm] using hs
    have hdiv : (p^(r+1)*m+s)/p = p^r*m+s/p := by
      rw [pow_succ', mul_assoc, Nat.add_comm,
        Nat.add_mul_div_left _ _ hp, Nat.add_comm]
    rw [factorial_valuation_div (p := p) (p^(r+1)*m+s), hdiv, ih _ _ hsd]
    have hpow : padicValNat p (p^(r+1)).factorial =
        padicValNat p (p^r).factorial + p^r := by
      rw [pow_succ', padicValNat_factorial_mul]
    rw [hpow, factorial_valuation_div (p := p) s]
    ring

/-- Quotient/remainder form of the prime-power block formula. -/
theorem factorial_valuation_power_split (r j : ℕ) :
    padicValNat p j.factorial =
      (j / p^r) * padicValNat p (p^r).factorial +
        padicValNat p (j / p^r).factorial + padicValNat p (j % p^r).factorial := by
  have h := factorial_valuation_power_add r (j / p^r) (j % p^r)
    (Nat.mod_lt _ (pow_pos (Fact.out : p.Prime).pos _))
  rwa [Nat.div_add_mod] at h

/-- Before the last prime block the factorial valuation is strictly smaller. -/
theorem factorial_valuation_lt_before_last_block {i j : ℕ} (h : i < p*(j/p)) :
    padicValNat p i.factorial < padicValNat p j.factorial := by
  have hp := (Fact.out : p.Prime).pos
  have hi : i / p < j / p := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [mul_comm] using h)
  have hm := factorial_valuation_mono (p := p) hi.le
  rw [factorial_valuation_div (p := p) i, factorial_valuation_div (p := p) j]
  omega

end TaylorGalois.Factorial
