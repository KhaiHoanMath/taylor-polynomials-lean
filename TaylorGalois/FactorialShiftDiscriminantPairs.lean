import TaylorGalois.FactorialShiftDiscriminantZeroFour
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Square discriminant pairs force a biased quadratic character

If the actual shifted sections in degrees `n` and `n+h`, both divisible
by four, have square discriminants, every prime in their common first
Newton interval sees `(n+s+1).ascFactorial h` as a nonzero square. This is
the arithmetic implication in Weinbaum's Proposition 4.12, before the
separate analytic zero-density argument.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Mittag
open Polynomial
open scoped NumberTheorySymbols

private theorem factorial_ratio_square {p s r h : ℕ} [Fact p.Prime]
    (hs : (s:ZMod p) ≠ 0) (hrh : r+h < p)
    (h₁ : IsSquare ((s:ZMod p)*(r.factorial:ZMod p)))
    (h₂ : IsSquare ((s:ZMod p)*((r+h).factorial:ZMod p))) :
    IsSquare (((r+1).ascFactorial h : ℕ):ZMod p) ∧
      (((r+1).ascFactorial h : ℕ):ZMod p) ≠ 0 := by
  have hrf : (r.factorial:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact mt (Fact.out : p.Prime).dvd_factorial.mp (by omega)
  have hrf' : ((r+h).factorial:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact mt (Fact.out : p.Prime).dvd_factorial.mp hrh.not_ge
  have hprod : (r.factorial:ZMod p)*(((r+1).ascFactorial h:ℕ):ZMod p) =
      ((r+h).factorial:ZMod p) := by
    simpa only [Nat.cast_mul] using
      congrArg (fun k : ℕ => (k:ZMod p)) (Nat.factorial_mul_ascFactorial r h)
  have hquot : ((s:ZMod p)*((r+h).factorial:ZMod p))/
      ((s:ZMod p)*(r.factorial:ZMod p)) = (((r+1).ascFactorial h:ℕ):ZMod p) := by
    rw [←hprod,←mul_assoc,mul_div_cancel_left₀ _ (mul_ne_zero hs hrf)]
  refine ⟨hquot ▸ h₂.div h₁,?_⟩
  intro hz
  rw [hz,mul_zero] at hprod
  exact hrf' hprod.symm

/-- The actual square-discriminant pair gives a nonzero-square rising
factorial at every prime in the common first interval. -/
theorem shifted_square_discriminant_pair_residue {p s n h : ℕ} [Fact p.Prime]
    (hs : 0 < s) (hseven : Even s) (hsp : s < p)
    (hpn : p ≤ n+s) (hnp : n+h+s < 2*p)
    (hn : n%4=0) (hnh : (n+h)%4=0)
    (hD : IsSquare (((shiftedExpIntegral s n).map (Int.castRingHom ℚ)).discr))
    (hDh : IsSquare (((shiftedExpIntegral s (n+h)).map (Int.castRingHom ℚ)).discr)) :
    IsSquare (((n+s+1).ascFactorial h:ℕ):ZMod p) ∧
      (((n+s+1).ascFactorial h:ℕ):ZMod p) ≠ 0 := by
  let r := n+s-p
  have hr : r+h < p := by dsimp [r]; omega
  have h₁ := shifted_integral_square_discr_zero_mod_four_test hs hseven hsp
    (r:=r) (by dsimp [r]; omega) (by omega) hn hD
  have h₂ := shifted_integral_square_discr_zero_mod_four_test hs hseven hsp
    (r:=r+h) (by dsimp [r]; omega) hr hnh hDh
  have hsp0 : (s:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hs hsp
  have H := factorial_ratio_square hsp0 hr h₁ h₂
  have hcast : ((r+1:ℕ):ZMod p) = ((n+s+1:ℕ):ZMod p) := by
    have he : n+s+1=(r+1)+p := by dsimp [r]; omega
    simp only [he,Nat.cast_add,ZMod.natCast_self,add_zero]
  have he : (((r+1).ascFactorial h:ℕ):ZMod p) =
      (((n+s+1).ascFactorial h:ℕ):ZMod p) := by
    rw [←ascPochhammer_nat_eq_natCast_ascFactorial (ZMod p),
      ←ascPochhammer_nat_eq_natCast_ascFactorial (ZMod p),hcast]
  exact he ▸ H

/-- Legendre-symbol form of the same actual-polynomial implication. -/
theorem shifted_square_discriminant_pair_legendre {p s n h : ℕ} [Fact p.Prime]
    (hs : 0 < s) (hseven : Even s) (hsp : s < p)
    (hpn : p ≤ n+s) (hnp : n+h+s < 2*p)
    (hn : n%4=0) (hnh : (n+h)%4=0)
    (hD : IsSquare (((shiftedExpIntegral s n).map (Int.castRingHom ℚ)).discr))
    (hDh : IsSquare (((shiftedExpIntegral s (n+h)).map (Int.castRingHom ℚ)).discr)) :
    legendreSym p (((n+s+1).ascFactorial h:ℕ):ℤ) = 1 := by
  obtain ⟨h₁,h₂⟩ := shifted_square_discriminant_pair_residue hs hseven hsp
    hpn hnp hn hnh hD hDh
  exact (legendreSym.eq_one_iff' p h₂).mpr h₁

end TaylorGalois.Mittag
