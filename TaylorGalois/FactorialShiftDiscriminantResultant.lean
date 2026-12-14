import TaylorGalois.FactorialShiftGaloisPolynomial
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# A discriminant identity for all shifted exponential sections

For the monic integral normalization P and its constant term a₀,
`X P' = (X-s)P - X^(n+1) + s a₀`. The resultant therefore gives the
division-free identity `a₀ disc(P) = (-1)^(n(n-1)/2) Res(P,X^(n+1)-s a₀)`.
No separability or irreducibility assumption is needed.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Mittag
open Polynomial

theorem shiftedExpIntegral_X_derivative (s n : ℕ) :
    X * (shiftedExpIntegral s n).derivative =
      (X-C (s:ℤ))*shiftedExpIntegral s n - X^(n+1) +
        C ((s:ℤ)*(shiftedExpIntegral s n).coeff 0) := by
  ext j
  cases j with
  | zero =>
    simp [sub_mul, coeff_sub, coeff_add]
  | succ j =>
    simp only [sub_mul, coeff_add, coeff_sub, coeff_X_mul, coeff_C_mul,
      coeff_derivative, coeff_X_pow, coeff_C, Nat.succ_ne_zero, ↓reduceIte, add_zero]
    rw [shiftedExpIntegral_coeff,shiftedExpIntegral_coeff]
    by_cases hj : j < n
    · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]
      have he : n-j=(n-(j+1))+1 := by omega
      have hs : n+s-(n-(j+1))=s+(j+1) := by omega
      rw [he,Nat.descFactorial_succ,hs,Nat.cast_mul,Nat.cast_add]
      push_cast
      ring
    · by_cases he : j=n
      · subst j
        simp
      · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
        ring

theorem shiftedExpIntegral_map_X_derivative (s n : ℕ) :
    let P := (shiftedExpIntegral s n).map (Int.castRingHom ℚ)
    X*P.derivative = (X-C (s:ℚ))*P-X^(n+1)+C ((s:ℚ)*P.coeff 0) := by
  simpa only [Polynomial.map_mul,Polynomial.map_X,←derivative_map,
    Polynomial.map_add,Polynomial.map_sub,Polynomial.map_C,map_natCast,Polynomial.map_natCast,
    Polynomial.map_pow,map_mul,coeff_map] using
    congrArg (Polynomial.map (Int.castRingHom ℚ)) (shiftedExpIntegral_X_derivative s n)

theorem shiftedExpIntegral_discriminant_resultant (s : ℕ) {n : ℕ} (hn : 0 < n) :
    let P := (shiftedExpIntegral s n).map (Int.castRingHom ℚ)
    P.coeff 0 * P.discr = (-1:ℚ)^(n*(n-1)/2) *
      resultant P (X^(n+1)-C ((s:ℚ)*P.coeff 0)) n (n+1) := by
  dsimp only
  let P := (shiftedExpIntegral s n).map (Int.castRingHom ℚ)
  have hmon : P.Monic := shiftedExpIntegral_map_monic ℚ s n
  have hd : P.natDegree = n := shiftedExpIntegral_map_natDegree ℚ s n
  have hder : P.derivative.natDegree = n-1 := by rw [natDegree_derivative,hd]
  have hx : X^(n+1)-C ((s:ℚ)*P.coeff 0) =
      -(X*P.derivative)+P*(X-C (s:ℚ)) := by
    have h := shiftedExpIntegral_map_X_derivative s n
    change X*P.derivative = (X-C (s:ℚ))*P-X^(n+1)+C ((s:ℚ)*P.coeff 0) at h
    linear_combination h
  have hadd := resultant_add_mul_right P (-(X*P.derivative)) (X-C (s:ℚ)) n (n+1)
    (by rw [natDegree_X_sub_C]; omega) hd.le
  rw [←hx] at hadd
  have hbound : (-(X*P.derivative)).natDegree ≤ n := by
    rw [natDegree_neg]
    exact (natDegree_mul_le).trans (by rw [natDegree_X,hder]; omega)
  have hres := resultant_add_right_deg P (-(X*P.derivative)) n n 1 hbound
  rw [←hd,coeff_natDegree,hmon.leadingCoeff,one_pow,one_mul,hd] at hres
  have hmul := resultant_mul_right P X P.derivative n hd.le
  rw [natDegree_X,hder,show 1+(n-1)=n by omega] at hmul
  have hX : resultant P X n 1 = (-1:ℚ)^n*P.coeff 0 := by
    have h := resultant_X_sub_C_right P n 0 hd.le
    rw [Polynomial.C_0,sub_zero,← coeff_zero_eq_eval_zero] at h
    exact h
  have hD := resultant_deriv (f := P) (natDegree_pos_iff_degree_pos.mp (by omega))
  rw [hd,hmon.leadingCoeff,mul_one] at hD
  have hneg : resultant P (-(X*P.derivative)) n n =
      (-1:ℚ)^n*resultant P (X*P.derivative) n n := by
    have h := resultant_C_mul_right P (X*P.derivative) n n (-1:ℚ)
    rw [Polynomial.C_neg,Polynomial.C_1,neg_one_mul] at h
    exact h
  change P.coeff 0*P.discr = _
  rw [hadd,hres,hneg,hmul,hX,hD]
  have he1 : ((-1:ℚ)^n)^2 = 1 := by rw [←pow_mul,mul_comm n 2,pow_mul]; norm_num
  have he2 : ((-1:ℚ)^(n*(n-1)/2))^2 = 1 := by
    rw [←pow_mul,mul_comm _ 2,pow_mul]; norm_num
  linear_combination -P.coeff 0*P.discr*he1-
    P.coeff 0*P.discr*((-1:ℚ)^n)^2*he2

end TaylorGalois.Mittag
