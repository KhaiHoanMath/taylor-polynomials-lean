import TaylorGalois.RandomCommonDegreeWindows
import TaylorGalois.RandomCommonDegreeXAdic

/-!
# The finite one-field factor-degree sieve

The general common-degree theorem is specialized to one residue field.
Its main term is ell^(-7/25), and its error remains polynomial in ell.
Both the smooth-part and zero-root exceptions are included.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

theorem commonDegree_single_main (q : ℕ) [Fact q.Prime]
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (4 : ℝ) * smoothDivisorCap ℓ * jointPrimeEuler (fun _ : Unit => q) ℓ ≤
      16 * (ℓ : ℝ)^(-7/25 : ℝ) := by
  have hx : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have he : jointPrimeEuler (fun _ : Unit => q) ℓ ≤ 2/(ℓ : ℝ) := by
    have hh := jointPrimeEuler_le (fun _ : Unit => q) ℓ
    simp only [Fintype.card_unit, pow_one] at hh
    exact hh.trans (div_le_div_of_nonneg_left (by norm_num) hx (by linarith))
  calc
    _ ≤ 4 * (2 * (ℓ : ℝ)^(18/25 : ℝ)) * (2/(ℓ : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (smoothDivisorCap_le ℓ hℓ) (by norm_num))
        he (jointPrimeEuler_nonneg _ _) (by positivity)
    _ = 16 * ((ℓ : ℝ)^(18/25 : ℝ) * (ℓ : ℝ)^(-1 : ℝ)) := by
      rw [Real.rpow_neg_one]
      ring
    _ = _ := by rw [← Real.rpow_add hx]; norm_num

theorem commonDegree_single_error (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (2*commonDegreeSieveOrder ℓ+1 : ℝ)*(smoothDivisorCap ℓ : ℝ)^2*
        2^(2*commonDegreeSieveOrder ℓ) ≤
      (6912*Real.exp 26)*(ℓ : ℝ)^31 := by
  have hT : (1 : ℝ) ≤ smoothDivisorCap ℓ := by
    have hh : 1 ≤ smoothDivisorCap ℓ := Nat.one_le_ceil_iff.mpr
      (Real.rpow_pos_of_pos (by exact_mod_cast hℓ) _)
    exact_mod_cast hh
  apply le_trans _ (commonDegree_four_error ℓ hℓ)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT (by decide : 2 ≤ 8)) (by positivity))
    (by positivity)

theorem regularCommonDegree_single_power_bound {L : ℕ} (q : ℕ) [Fact q.Prime]
    {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a)
    (n m ℓ s : ℕ) (k : Unit → ℕ) (hℓ : 1 ≤ ℓ)
    (hk : ∀ u, s+2*commonDegreeSieveOrder ℓ*ℓ ≤ k u)
    (hm : ∀ u, s+k u+2*commonDegreeSieveOrder ℓ*ℓ ≤ m) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (regularCommonDegreeEvent (fun _ : Unit => q) ℓ s (smoothDivisorCap ℓ) k) ≤
      16*(ℓ : ℝ)^(-7/25 : ℝ)+
        (6912*Real.exp 26)*(ℓ : ℝ)^31*
          jointBoundedDiscrepancy (fun _ : Unit => q) p n m := by
  have hv : (6 : ℝ)*Fintype.card Unit*(1+Real.log ℓ) ≤
      2*commonDegreeSieveOrder ℓ+1 := by
    have hh := commonDegreeSieveOrder_harmonic ℓ
    have hl := Real.log_natCast_nonneg ℓ
    norm_num only [Fintype.card_unit, Nat.cast_one, mul_one]
    linarith only [hh, hl]
  have hb := regularCommonDegree_mass_le (fun _ : Unit => q) hp n m ℓ s (smoothDivisorCap ℓ)
    (commonDegreeSieveOrder ℓ) k hk hm hv
  norm_num only [Fintype.card_unit, Nat.cast_one, Nat.add_one, Nat.reduceAdd,
    Nat.reduceMul, pow_one, show (2 : ℝ)^2 = 4 by norm_num] at hb
  exact hb.trans (add_le_add (commonDegree_single_main q ℓ hℓ)
    (mul_le_mul_of_nonneg_right (commonDegree_single_error ℓ hℓ)
      (jointBoundedDiscrepancy_nonneg _ p n m)))

/-- An actual one-field factor-degree bound, including repeated and zero-root
factors. The hypotheses are finite degree budgets, not probability assumptions. -/
theorem single_factor_degree_mass_le {L n : ℕ} (q : ℕ) [Fact q.Prime]
    {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (m ℓ k σ : ℕ) (hℓ : 800 ≤ ℓ) (hlog : 1000 ≤ Real.log ℓ)
    (hσ : σ ≤ n)
    (hmdeg : smoothDegreeCap ℓ+ℓ ≤ m)
    (hmmul : 2*ℓ*smoothMomentOrder ℓ ≤ m)
    (hk : smoothDegreeCap ℓ+2*commonDegreeSieveOrder ℓ*ℓ+σ ≤ k+1)
    (hm : smoothDegreeCap ℓ+k+2*commonDegreeSieveOrder ℓ*ℓ ≤ m) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (jointFactorDegreeEvent (fun _ : Unit => q) k) ≤
      smoothDegreeConstant*(ℓ : ℝ)^(-3/5 : ℝ)+
        (400/199 : ℝ)*(ℓ : ℝ)^(-1/40000 : ℝ)+
        3*jointBoundedDiscrepancy (fun _ : Unit => q) p n m +
        zeroResidueMass q p^σ +
        (σ : ℝ)*(16*(ℓ : ℝ)^(-7/25 : ℝ)+
          (6912*Real.exp 26)*(ℓ : ℝ)^31*
            jointBoundedDiscrepancy (fun _ : Unit => q) p n m) := by
  letI : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
  have hreg := smoothRegular_failure_mass_le (fun _ : Unit => q) hp n m ℓ hℓ hlog hmdeg hmmul
  simp only [Fintype.card_unit, Nat.cast_one, one_mul] at hreg
  have hcover := jointFactor_window_mass_le (fun _ : Unit => q) hp hs {k} ℓ
    (smoothDegreeCap ℓ) (smoothDivisorCap ℓ) σ hσ
  simp only [mem_singleton, exists_eq_left, sum_singleton, Fintype.sum_unique] at hcover
  apply hcover.trans
  apply add_le_add
  · exact add_le_add hreg le_rfl
  · calc
      _ ≤ ∑ _r : Unit → Fin σ,
          (16*(ℓ : ℝ)^(-7/25 : ℝ)+(6912*Real.exp 26)*(ℓ : ℝ)^31*
            jointBoundedDiscrepancy (fun _ : Unit => q) p n m) := by
        apply sum_le_sum
        intro r _
        apply regularCommonDegree_single_power_bound q hp n m ℓ (smoothDegreeCap ℓ)
          (fun u => k-(r u).val) (by omega)
        · intro u
          have := (r u).isLt
          omega
        · intro u
          omega
      _ = _ := by simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_unit,
        Fintype.card_fin, pow_one, nsmul_eq_mul]

end TaylorGalois.RandomPolynomial
