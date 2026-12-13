import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Lean.Elab.Tactic.Omega

/-!
# Finite separation of polynomial Farey fractions

A reduced proper fraction G/H with H monic of degree d is uniquely
specified by the first 2d coefficients of its Laurent expansion at
infinity. We express that expansion as a formal power series after
reversing both polynomials at degree d, so no analytic or Haar-measure
assumption is needed.

This is the separation argument in Lemma 6.2 of Bary-Soroker,
Koukoulopoulos and Kozma, *Irreducibility of random polynomials:
general measures*, https://arxiv.org/abs/2007.14567.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.RandomPolynomial
open Polynomial
open scoped PowerSeries

variable {K : Type*} [Field K]

/-- The expansion at infinity, written in the reciprocal variable. -/
def reciprocalSeries (d : ℕ) (G H : K[X]) : K⟦X⟧ :=
  (G.reflect d : K⟦X⟧) * (H.reflect d : K⟦X⟧)⁻¹

/-- The first 2d nonconstant coefficients of the expansion at infinity. -/
def fareyCoefficients (d : ℕ) (G H : K[X]) : Fin (2*d) → K :=
  fun i => PowerSeries.coeff (i.val+1) (reciprocalSeries d G H)

private theorem reflected_denominator_constant {d : ℕ} {H : K[X]}
    (hH : H.Monic) (hd : H.natDegree = d) :
    PowerSeries.constantCoeff (H.reflect d : K⟦X⟧) = 1 := by
  simp only [Polynomial.constantCoeff_coe,coeff_reflect,revAt_zero,← hd]
  exact hH.coeff_natDegree

private theorem reciprocalSeries_constant {d : ℕ} {G H : K[X]}
    (hG : G.degree < d) : PowerSeries.coeff 0 (reciprocalSeries d G H) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [reciprocalSeries,map_mul,Polynomial.constantCoeff_coe,coeff_reflect,revAt_zero]
  rw [coeff_eq_zero_of_degree_lt hG,zero_mul]

private theorem trunc_mul_congr {N : ℕ} {φ ψ : K⟦X⟧}
    (h : PowerSeries.trunc N φ = PowerSeries.trunc N ψ) (ω : K⟦X⟧) :
    PowerSeries.trunc N (φ*ω) = PowerSeries.trunc N (ψ*ω) := by
  rw [← PowerSeries.trunc_trunc_mul φ ω,h,PowerSeries.trunc_trunc_mul]

/-- Equality of the 2d coefficients forces equality after clearing denominators. -/
theorem fareyCoefficients_cross_mul {d : ℕ} {G H G' H' : K[X]}
    (hH : H.Monic) (hd : H.natDegree = d) (hG : G.degree < d)
    (hH' : H'.Monic) (hd' : H'.natDegree = d) (hG' : G'.degree < d)
    (he : fareyCoefficients d G H = fareyCoefficients d G' H') :
    G * H' = G' * H := by
  have htr : PowerSeries.trunc (2*d+1) (reciprocalSeries d G H) =
      PowerSeries.trunc (2*d+1) (reciprocalSeries d G' H') := by
    ext i
    simp only [PowerSeries.coeff_trunc]
    by_cases hi : i < 2*d+1
    · rw [if_pos hi,if_pos hi]
      by_cases hz : i=0
      · subst i
        rw [reciprocalSeries_constant hG,reciprocalSeries_constant hG']
      · have hj : i-1 < 2*d := by omega
        have hh := congrFun he ⟨i-1,hj⟩
        simpa only [fareyCoefficients,show i-1+1=i by omega] using hh
    · rw [if_neg hi,if_neg hi]
  have hB := reflected_denominator_constant hH hd
  have hD := reflected_denominator_constant hH' hd'
  have hleft : reciprocalSeries d G H * (H.reflect d : K⟦X⟧) =
      (G.reflect d : K⟦X⟧) := by
    simp only [reciprocalSeries,mul_assoc,PowerSeries.inv_mul_cancel _ (by rw [hB]; exact one_ne_zero),mul_one]
  have hright : reciprocalSeries d G' H' * (H'.reflect d : K⟦X⟧) =
      (G'.reflect d : K⟦X⟧) := by
    simp only [reciprocalSeries,mul_assoc,PowerSeries.inv_mul_cancel _ (by rw [hD]; exact one_ne_zero),mul_one]
  have hcross := trunc_mul_congr htr ((H.reflect d : K⟦X⟧)*(H'.reflect d : K⟦X⟧))
  have hleft' : reciprocalSeries d G H *
      ((H.reflect d : K⟦X⟧)*(H'.reflect d : K⟦X⟧)) =
      (G.reflect d : K⟦X⟧)*(H'.reflect d : K⟦X⟧) := by
    rw [← mul_assoc,hleft]
  have hright' : reciprocalSeries d G' H' *
      ((H.reflect d : K⟦X⟧)*(H'.reflect d : K⟦X⟧)) =
      (G'.reflect d : K⟦X⟧)*(H.reflect d : K⟦X⟧) := by
    rw [mul_comm (H.reflect d : K⟦X⟧) (H'.reflect d : K⟦X⟧),← mul_assoc,hright]
  rw [hleft',hright',← Polynomial.coe_mul,← Polynomial.coe_mul] at hcross
  have hGd : G.natDegree ≤ d := natDegree_le_of_degree_le hG.le
  have hG'd : G'.natDegree ≤ d := natDegree_le_of_degree_le hG'.le
  have hgr : (G.reflect d).natDegree ≤ d := natDegree_reflect_le.trans (max_le le_rfl hGd)
  have hg'r : (G'.reflect d).natDegree ≤ d := natDegree_reflect_le.trans (max_le le_rfl hG'd)
  have hhr : (H.reflect d).natDegree ≤ d := natDegree_reflect_le.trans (max_le le_rfl hd.le)
  have hh'r : (H'.reflect d).natDegree ≤ d := natDegree_reflect_le.trans (max_le le_rfl hd'.le)
  have hld : (G.reflect d * H'.reflect d).natDegree < 2*d+1 :=
    lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add hgr hh'r)) (by omega)
  have hrd : (G'.reflect d * H.reflect d).natDegree < 2*d+1 :=
    lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add hg'r hhr)) (by omega)
  rw [PowerSeries.trunc_coe_eq_self hld,PowerSeries.trunc_coe_eq_self hrd] at hcross
  have he' : (G*H').reflect (d+d) = (G'*H).reflect (d+d) := by
    rw [reflect_mul _ _ hGd hd'.le,reflect_mul _ _ hG'd hd.le]
    exact hcross
  simpa only [reflect_reflect] using congrArg (Polynomial.reflect (d+d)) he'

/-- Reduced proper fractions of the same monic denominator degree are separated by 2d coefficients. -/
theorem fareyCoefficients_eq_iff {d : ℕ} {G H G' H' : K[X]}
    (hH : H.Monic) (hd : H.natDegree = d) (hG : G.degree < d)
    (hcop : IsCoprime G H)
    (hH' : H'.Monic) (hd' : H'.natDegree = d) (hG' : G'.degree < d) :
    fareyCoefficients d G H = fareyCoefficients d G' H' ↔ G = G' ∧ H = H' := by
  constructor
  · intro he
    have hm := fareyCoefficients_cross_mul hH hd hG hH' hd' hG' he
    have hdiv : H ∣ H' := hcop.symm.dvd_of_dvd_mul_left (by
      rw [hm]
      exact dvd_mul_left H G')
    have hh : H' = H := eq_of_monic_of_dvd_of_natDegree_le hH hH' hdiv (by rw [hd,hd'])
    subst H'
    exact ⟨mul_right_cancel₀ hH.ne_zero hm,rfl⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- Reduced fractions with a monic denominator of a specified degree. -/
def FareyPair (K : Type*) [Field K] (d : ℕ) :=
  {u : K[X] × K[X] // u.2.Monic ∧ u.2.natDegree = d ∧
    u.1.degree < d ∧ IsCoprime u.1 u.2}

/-- The finite coefficient vector associated with a reduced proper fraction. -/
def fareyFingerprint {d : ℕ} (u : FareyPair K d) : Fin (2*d) → K :=
  fareyCoefficients d u.val.1 u.val.2

theorem fareyFingerprint_injective {d : ℕ} : Function.Injective (fareyFingerprint (K := K) (d := d)) := by
  intro u v he
  have h := (fareyCoefficients_eq_iff u.property.1 u.property.2.1 u.property.2.2.1
    u.property.2.2.2 v.property.1 v.property.2.1 v.property.2.2.1).mp he
  exact Subtype.ext (Prod.ext h.1 h.2)

/-- Finiteness follows directly from the proved coefficient separation. -/
instance fareyPairFintype [Fintype K] {d : ℕ} : Fintype (FareyPair K d) :=
  Fintype.ofInjective fareyFingerprint fareyFingerprint_injective

end TaylorGalois.RandomPolynomial
