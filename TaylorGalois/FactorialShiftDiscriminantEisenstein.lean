import TaylorGalois.FactorialShiftDiscriminantFactors
import TaylorGalois.FactorialValuation
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic

/-! # The actual Eisenstein factor in the first prime interval -/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Mittag
open Polynomial SchurTruncatedExponential IsLocalRing

private theorem factorial_val_below_twice {p : ℕ} [Fact p.Prime] {j : ℕ}
    (hj : j < 2*p) : padicValNat p j.factorial = if p ≤ j then 1 else 0 := by
  rw [Factorial.factorial_valuation_div]
  by_cases h : p ≤ j
  · have hd : j/p=1 := Nat.div_eq_of_lt_le (by simpa using h) (by simpa using hj)
    simp [h,hd]
  · simp [h,Nat.div_eq_of_lt (by omega : j<p)]

theorem shiftedExpIntegral_padic_constant_valuation {p s n r : ℕ} [Fact p.Prime]
    (hs : s < p) (hN : n+s = p+r) (hr : r < p) :
    (((shiftedExpIntegral s n).map (Int.castRingHom ℤ_[p])).coeff 0).valuation = 1 := by
  have hdesc : (n+s).descFactorial n ≠ 0 :=
    (Nat.descFactorial_pos.mpr (by omega)).ne'
  have hfac := congrArg (padicValNat p)
    (Nat.factorial_mul_descFactorial (n:=n+s) (k:=n) (by omega))
  rw [padicValNat.mul (Nat.factorial_ne_zero _) hdesc,
    show n+s-n=s by omega,
    factorial_val_below_twice (by omega : n+s<2*p),if_pos (by omega)] at hfac
  have hsf : padicValNat p s.factorial=0 :=
    padicValNat.eq_zero_of_not_dvd (mt (Fact.out : p.Prime).dvd_factorial.mp hs.not_ge)
  rw [hsf,zero_add] at hfac
  have hval : (((n+s).descFactorial n : ℤ_[p]) : ℚ_[p]).valuation = (1:ℤ) := by
    rw [PadicInt.coe_natCast,Padic.valuation_natCast,hfac]
    norm_num
  rw [PadicInt.valuation_coe] at hval
  have hv : ((n+s).descFactorial n : ℤ_[p]).valuation=1 := by exact_mod_cast hval
  simpa only [shiftedExpIntegral_map_coeff,Nat.zero_le,if_true,Nat.sub_zero] using hv

theorem shiftedExpIntegral_padic_eisenstein {p s n r : ℕ} [Fact p.Prime]
    (hs : s < p) (hN : n+s = p+r) (hr : r < p) :
    ∃ g h : ℤ_[p][X], g.Monic ∧ h.Monic ∧
      (shiftedExpIntegral s n).map (Int.castRingHom ℤ_[p]) = g*h ∧
      g.natDegree = p-s ∧ h.natDegree = r ∧
      g.map PadicInt.toZMod = X^(p-s) ∧
      h.map PadicInt.toZMod = schG (ZMod p) r ∧ IsCoprime g h ∧
      g.IsEisensteinAt (maximalIdeal ℤ_[p]) := by
  obtain ⟨g,h,hg,hh,hP,hgd,hhd,hgmap,hhmap,hcop⟩ :=
    shiftedExpIntegral_padic_factors (k:=1) (by simpa using hs.le)
      (by simpa using hN) hr
  refine ⟨g,h,hg,hh,hP,by simpa using hgd,hhd,by simpa using hgmap,hhmap,hcop,?_⟩
  apply hg.isEisensteinAt_of_mem_of_notMem (Ideal.IsMaximal.ne_top inferInstance)
  · intro j hj
    have hc := congrArg (fun Q : (ZMod p)[X] => Q.coeff j) hgmap
    simp only [coeff_map,coeff_X_pow] at hc
    rw [if_neg (by omega : ¬j=1*p-s)] at hc
    rw [← PadicInt.ker_toZMod,RingHom.mem_ker]
    exact hc
  · let P := (shiftedExpIntegral s n).map (Int.castRingHom ℤ_[p])
    have hv : (P.coeff 0).valuation=1 := shiftedExpIntegral_padic_constant_valuation hs hN hr
    have hne : P.coeff 0 ≠ 0 := by
      intro hzero
      rw [hzero,PadicInt.valuation_zero] at hv
      omega
    have hnot : P.coeff 0 ∉ (maximalIdeal ℤ_[p])^2 := by
      rw [PadicInt.maximalIdeal_eq_span_p,Ideal.span_singleton_pow,
        PadicInt.mem_span_pow_iff_le_valuation _ hne,hv]
      omega
    intro hmem
    apply hnot
    rw [show P=g*h from hP,mul_coeff_zero]
    exact Ideal.mul_mem_right (h.coeff 0) _ hmem

end TaylorGalois.Mittag
