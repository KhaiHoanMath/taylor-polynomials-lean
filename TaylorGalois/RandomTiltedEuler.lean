import TaylorGalois.RandomPrimeHarmonic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Field.GeomSum

/-!
# Tilted Euler products for smooth polynomials

These finite estimates implement the analytic Rankin input in BSK
Lemma 9.1. The first-order prime sum retains its harmonic coefficient one;
the squared-prime contribution is bounded by a geometric series.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

theorem inverse_one_sub_le_exp {x : ℝ} (_hx : 0 ≤ x) (hx' : x ≤ 3/4) :
    (1-x)⁻¹ ≤ Real.exp (x+4*x^2) := by
  have hp : 0 < 1-x := by linarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  have he : (1-x)⁻¹-1 = x/(1-x) := by field_simp; ring
  rw [he] at hl
  have hb : x/(1-x) ≤ x+4*x^2 := by
    apply (div_le_iff₀ hp).mpr
    have hm := mul_nonneg (sq_nonneg x) (show 0 ≤ 3-4*x by linarith)
    nlinarith
  rw [← Real.exp_log (inv_pos.mpr hp)]
  exact Real.exp_le_exp.mpr (hl.trans hb)

theorem inverse_euler_le_exp {A : Type*} (s : Finset A) (w : A → ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hw' : ∀ a ∈ s, w a ≤ 3/4) :
    (∏ a ∈ s, (1-w a))⁻¹ ≤ Real.exp ((∑ a ∈ s,w a)+4*(∑ a ∈ s,(w a)^2)) := by
  rw [← prod_inv_distrib]
  calc
    _ ≤ ∏ a ∈ s, Real.exp (w a+4*(w a)^2) := by
      apply prod_le_prod
      · intro a ha
        exact inv_nonneg.mpr (by linarith [hw' a ha])
      · intro a ha
        exact inverse_one_sub_le_exp (hw a ha) (hw' a ha)
    _ = _ := by rw [← Real.exp_sum,sum_add_distrib,← mul_sum]

variable (K : Type*) [Field K] [Fintype K]

theorem sum_primePolynomialsUpTo_weight_le (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∑ P ∈ primePolynomialsUpTo K m,r^P.natDegree) ≤
      ∑ d ∈ Icc 1 m, ((Fintype.card K : ℝ)*r)^d/d := by
  have hmap : ∀ P ∈ primePolynomialsUpTo K m, P.natDegree ∈ Icc 1 m := by
    intro P hP
    obtain ⟨_,hd,hi⟩ := (mem_primePolynomialsUpTo K m P).mp hP
    exact mem_Icc.mpr ⟨hi.natDegree_pos,hd⟩
  calc
    _ = ∑ d ∈ Icc 1 m, ∑ P ∈ primePolynomialsUpTo K m with P.natDegree=d,
        r^P.natDegree := (sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ _ := by
      apply sum_le_sum
      intro d hd
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
      rw [primePolynomialsUpTo_degree_fiber K (mem_Icc.mp hd).2,
        sum_image (fun P _ Q _ h => Subtype.ext h)]
      have he : (∑ P ∈ primePolynomials K d,r^P.val.natDegree) =
          (primePolynomialCount K d : ℝ)*r^d := by
        calc
          _ = ∑ _P ∈ primePolynomials K d,r^d :=
            sum_congr rfl (fun P _ => by rw [P.property.2])
          _ = _ := by simp only [sum_const,nsmul_eq_mul,primePolynomialCount]
      rw [he]
      apply (le_div_iff₀ hd0).mpr
      have hc : (primePolynomialCount K d : ℝ)*d ≤ (Fintype.card K : ℝ)^d := by
        exact_mod_cast primePolynomialCount_mul_degree_le K d
      have hh := mul_le_mul_of_nonneg_right hc (pow_nonneg hr d)
      rw [mul_pow]
      nlinarith

theorem sum_unitPrime_weight_le (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∑ P ∈ unitPrimePolynomialsUpTo K m,r^P.natDegree) ≤
      ∑ d ∈ Icc 1 m, ((Fintype.card K : ℝ)*r)^d/d := by
  apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun P _ _ => pow_nonneg hr _)).trans
  exact sum_primePolynomialsUpTo_weight_le K m hr

theorem geometric_log_sum_le (m : ℕ) {b : ℝ} (hb : 0 ≤ b) (hb1 : b < 1) :
    (∑ d ∈ Icc 1 m, b^d/d) ≤ b/(1-b) := by
  have he : Icc 1 m = Ico 1 (m+1) := by ext d; simp
  calc
    _ ≤ ∑ d ∈ Icc 1 m,b^d := by
      apply sum_le_sum
      intro d hd
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
      exact div_le_self (pow_nonneg hb _) hd1
    _ = (b-b^(m+1))/(1-b) := by rw [he,geom_sum_Ico' hb1.ne (by omega),pow_one]
    _ ≤ _ := div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hb _)) (by linarith)

theorem tilted_log_sum_le (m : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    (∑ d ∈ Icc 1 m, a^d/d) ≤ (1+Real.log m)+(m : ℝ)*(a-1)*a^m := by
  have ht (d : ℕ) (hd : d ∈ Icc 1 m) : a^d/d ≤ 1/(d : ℝ)+(a-1)*a^m := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
    have hg : (∑ j ∈ range d,a^j) ≤ (d : ℝ)*a^m := by
      calc
        _ ≤ ∑ _j ∈ range d,a^m := sum_le_sum (fun j hj =>
          pow_le_pow_right₀ ha ((Nat.le_of_lt (mem_range.mp hj)).trans (mem_Icc.mp hd).2))
        _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]
    have hm := mul_le_mul_of_nonneg_right hg (show 0 ≤ a-1 by linarith)
    rw [geom_sum_mul] at hm
    apply (div_le_iff₀ hd0).mpr
    rw [add_mul,div_mul_cancel₀ _ hd0.ne']
    nlinarith
  calc
    _ ≤ ∑ d ∈ Icc 1 m,(1/(d : ℝ)+(a-1)*a^m) := sum_le_sum ht
    _ = (harmonic m : ℝ)+(m : ℝ)*(a-1)*a^m := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      have hh : (∑ d ∈ Icc 1 m,1/(d : ℝ)) = harmonic m := by
        simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
      rw [hh]
      simp
      ring
    _ ≤ _ := add_le_add (harmonic_le_one_add_log m) le_rfl

theorem unitPrime_inverse_euler_tilted (m : ℕ) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 3/4) (ha : 1 ≤ (Fintype.card K : ℝ)*r)
    (hb : (Fintype.card K : ℝ)*r^2 < 1) :
    (∏ P ∈ unitPrimePolynomialsUpTo K m,(1-r^P.natDegree))⁻¹ ≤
      Real.exp ((1+Real.log m)+(m : ℝ)*((Fintype.card K : ℝ)*r-1)*
        ((Fintype.card K : ℝ)*r)^m +
        4*(((Fintype.card K : ℝ)*r^2)/(1-(Fintype.card K : ℝ)*r^2))) := by
  have hs := sum_unitPrime_weight_le K m hr
  have hs1 := hs.trans (tilted_log_sum_le m ha)
  have hs2 : (∑ P ∈ unitPrimePolynomialsUpTo K m,(r^P.natDegree)^2) ≤
      ((Fintype.card K : ℝ)*r^2)/(1-(Fintype.card K : ℝ)*r^2) := by
    have hh := (sum_unitPrime_weight_le K m (sq_nonneg r)).trans
      (geometric_log_sum_le m (by positivity) hb)
    have he : (∑ P ∈ unitPrimePolynomialsUpTo K m,(r^P.natDegree)^2) =
        ∑ P ∈ unitPrimePolynomialsUpTo K m,(r^2)^P.natDegree := by
      apply sum_congr rfl
      intro P _
      rw [← pow_mul,← pow_mul,Nat.mul_comm]
    rw [he]
    exact hh
  have hw (P : K[X]) (hP : P ∈ unitPrimePolynomialsUpTo K m) :
      r^P.natDegree ≤ 3/4 :=
    (pow_le_of_le_one hr (by linarith)
      ((mem_unitPrimePolynomialsUpTo K m P).mp hP).2.2.1.natDegree_pos.ne').trans hr'
  have hh := inverse_euler_le_exp (unitPrimePolynomialsUpTo K m)
    (fun P : K[X] => r^P.natDegree) (fun P _ => pow_nonneg hr _) hw
  exact hh.trans (Real.exp_le_exp.mpr (by linarith))

end TaylorGalois.RandomPolynomial
