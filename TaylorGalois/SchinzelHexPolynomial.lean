import TaylorGalois.SchinzelMirror
import TaylorGalois.SchinzelListPolynomial
import Mathlib.Algebra.Polynomial.Expand

/-!
Polynomial realization of Schinzel's support-parity argument.
Source: Schinzel, Colloq. Math. 9 (1962), pp.292–294,
with the correction in volume 12 (1964), p.289.
All identities here are proved directly.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Schinzel
open Polynomial

/-- Reflection with the degree and trailing degree recorded. -/
theorem hex_mirror {a b c d A : ℕ} {ε₁ ε₂ ε₃ ε₄ : ℤ} {G : ℤ[X]}
    (_ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hdA : d < A)
    (hshape : G = 1+C ε₁*X^a+C ε₂*X^b+C ε₃*X^c+C ε₄*X^d+X^A)
    (hdeg : G.natDegree = A) (htrail : G.natTrailingDegree = 0) :
    G.mirror = X^A+C ε₁*X^(A-a)+C ε₂*X^(A-b)+C ε₃*X^(A-c)+C ε₄*X^(A-d)+1 := by
  have h1 : reflect A (1 : ℤ[X]) = X^A := reflect_one A
  rw [mirror,reverse,hdeg,htrail,pow_zero,mul_one,hshape]
  simp only [reflect_add,reflect_C_mul_X_pow,reflect_monomial,h1,
    revAt_le (by omega : a ≤ A),revAt_le (by omega : b ≤ A),
    revAt_le (by omega : c ≤ A),revAt_le hdA.le,revAt_le (le_refl A),
    Nat.sub_self,pow_zero]

private theorem unit_mod_two {ε : ℤ} (hε : ε^2 = 1) : (ε : ZMod 2) = 1 := by
  rcases sq_eq_one_iff.mp hε with h | h
  · rw [h]; rfl
  · rw [h]; decide

/-- The reciprocal-product equation gives the support parity condition. -/
theorem hex_evenCounts {A k a b c d : ℕ} {ε₁ ε₂ ε₃ ε₄ : ℤ} {G : ℤ[X]}
    (hk : 0 < k) (hkA : k < A) (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hdA : d < A)
    (hε₁ : ε₁^2 = 1) (hε₂ : ε₂^2 = 1) (hε₃ : ε₃^2 = 1) (hε₄ : ε₄^2 = 1)
    (hshape : G = 1+C ε₁*X^a+C ε₂*X^b+C ε₃*X^c+C ε₄*X^d+X^A)
    (hdeg : G.natDegree = A) (htrail : G.natTrailingDegree = 0)
    (hprod : numerator A k * (numerator A k).mirror = G*G.mirror) :
    EvenCounts (distances a b c d A) := by
  let φ := Int.castRingHom (ZMod 2)
  have hG : G.map φ = sumPowers [0,a,b,c,d,A] := by
    simp only [hshape,Polynomial.map_add,Polynomial.map_one,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_pow,map_X,φ,Int.coe_castRingHom,
      unit_mod_two hε₁,unit_mod_two hε₂,unit_mod_two hε₃,unit_mod_two hε₄,
      C_1,one_mul,sumPowers_cons,sumPowers_nil,pow_zero,add_zero]
    ac_rfl
  have hGm : G.mirror.map φ = sumPowers ([0,a,b,c,d,A].map (fun v => A-v)) := by
    rw [hex_mirror ha hab hbc hcd hdA hshape hdeg htrail]
    simp only [Polynomial.map_add,Polynomial.map_one,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_pow,map_X,φ,Int.coe_castRingHom,
      unit_mod_two hε₁,unit_mod_two hε₂,unit_mod_two hε₃,unit_mod_two hε₄,
      C_1,one_mul,List.map_cons,List.map_nil,sumPowers_cons,sumPowers_nil,
      Nat.sub_zero,Nat.sub_self,pow_zero,add_zero]
    ac_rfl
  have hF (j : ℕ) : (numerator A j).map φ = X^A+1 := by
    simp only [numerator,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
      Polynomial.map_pow,map_X,Polynomial.map_C,Polynomial.map_one]
    change X^A-C (2 : ZMod 2)*X^j+1 = X^A+1
    rw [show (2 : ZMod 2) = 0 by decide,C_0,zero_mul,sub_zero]
  have h := congrArg (Polynomial.map φ) hprod
  rw [numerator_mirror hk hkA] at h
  simp only [Polynomial.map_mul,hF,hG,hGm] at h
  exact evenCounts_of_binary_product ha hab hbc hcd hdA h.symm

/-- The upper-half coefficients of the numerator autocorrelation. -/
theorem numerator_correlation_coeff {A k t : ℕ}
    (hk : 0 < k) (hkA : k < A) (ht : 0 < t) (htA : t < A) :
    (numerator A k * (numerator A k).mirror).coeff (A+t) =
      -2*(if k=t then 1 else 0)-2*(if A-k=t then 1 else 0) := by
  rw [numerator_mirror hk hkA,numerator_product hkA.le,coeff_sub,coeff_add]
  have hsq : ((X^A+1 : ℤ[X])^2).coeff (A+t) = 0 := by
    simp only [pow_two,add_mul,mul_add,mul_one,one_mul,← pow_add,
      coeff_add,coeff_X_pow,coeff_one]
    simp (disch := omega) only [if_neg]
    norm_num
  have hfour : ((4 : ℤ[X])*X^A).coeff (A+t) = 0 := by
    change (C (4 : ℤ)*X^A).coeff (A+t) = 0
    simp only [coeff_C_mul_X_pow]
    simp (disch := omega) only [if_neg]
  rw [hsq,hfour,zero_add,zero_sub,mul_assoc,coeff_C_mul]
  simp only [add_mul,mul_add,one_mul,← pow_add,
    coeff_add,coeff_X_pow,Nat.add_left_cancel_iff]
  simp (disch := omega) only [if_neg]
  simp only [show (t=k) ↔ (k=t) from eq_comm,
    show (t=A-k) ↔ (A-k=t) from eq_comm]
  ring

theorem numerator_correlation_nonpos {A k t : ℕ}
    (hk : 0 < k) (hkA : k < A) (ht : 0 < t) (htA : t < A) :
    (numerator A k * (numerator A k).mirror).coeff (A+t) ≤ 0 := by
  rw [numerator_correlation_coeff hk hkA ht htA]
  split_ifs <;> norm_num

end TaylorGalois.Schinzel
