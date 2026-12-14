import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

/-! # An explicit quadratic nonresidue class for a positive shift

Every prime congruent to `-1` modulo `4*s` makes `-s` a nonsquare. The
auxiliary composite modulus `4*s-1` admits the square root `2*s` of `s`;
Jacobi periodicity then gives the prime statement without choosing an
unspecified nonprincipal character class.
-/

namespace TaylorGalois.Mittag
open scoped NumberTheorySymbols

theorem shifted_jacobi_negative_class {s : ℕ} (hs : 0 < s) :
    jacobiSym (-(s:ℤ)) (4*s-1) = -1 := by
  let q := 4*s-1
  have hq : q+1=4*s := by dsimp [q]; omega
  have hodd : Odd q := by rw [Nat.odd_iff]; omega
  have hfour : q%4=3 := by omega
  have hcop : (2*s).Coprime q := by
    apply Nat.eq_one_of_dvd_one
    have h₁ := Nat.gcd_dvd_left (2*s) q
    have h₂ := Nat.gcd_dvd_right (2*s) q
    have h₃ : Nat.gcd (2*s) q ∣ 4*s :=
      h₁.trans ⟨2,by omega⟩
    have h := Nat.dvd_sub h₃ h₂
    simpa only [show 4*s-q=1 by omega] using h
  have hcop' : (2*(s:ℤ)).gcd q = 1 := by
    have hh : Nat.gcd (2*s) q = 1 := hcop
    exact_mod_cast hh
  have hcong : (s:ℤ) ≡ (2*(s:ℤ))^2 [ZMOD (q:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨(s:ℤ),?_⟩
    have hq' : (q:ℤ)+1=4*(s:ℤ) := by exact_mod_cast hq
    nlinarith
  have hsq : jacobiSym (s:ℤ) q = 1 :=
    (jacobiSym.mod_left' hcong).trans (jacobiSym.sq_one' hcop')
  change jacobiSym (-(s:ℤ)) q = -1
  rw [jacobiSym.neg _ hodd,hsq,mul_one,ZMod.χ₄_nat_three_mod_four hfour]

theorem shifted_legendre_negative_class {s p : ℕ} (hs : 0 < s)
    [hp : Fact p.Prime] (hclass : p%(4*s)=4*s-1) :
    legendreSym p (-(s:ℤ)) = -1 := by
  have htwo : p ≠ 2 := by
    intro hp2
    rw [hp2,Nat.mod_eq_of_lt (by omega)] at hclass
    omega
  have hodd := hp.out.odd_of_ne_two htwo
  rw [jacobiSym.legendreSym.to_jacobiSym,
    jacobiSym.mod_right (-(s:ℤ)) hodd]
  simpa only [Int.natAbs_neg,Int.natAbs_natCast,hclass] using
    shifted_jacobi_negative_class hs

theorem shifted_neg_nonsquare_in_class {s p : ℕ} (hs : 0 < s)
    [Fact p.Prime] (hclass : p%(4*s)=4*s-1) :
    ¬ IsSquare (-(s:ZMod p)) := by
  have h := (legendreSym.eq_neg_one_iff p).mp
    (shifted_legendre_negative_class hs hclass)
  simpa only [Int.cast_neg,Int.cast_natCast] using h

end TaylorGalois.Mittag
