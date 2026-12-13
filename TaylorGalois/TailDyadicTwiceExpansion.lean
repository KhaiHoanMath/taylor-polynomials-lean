import TaylorGalois.TailDyadicExpansion

/-!
# Quadratic dyadic cancellation with an extra factor of two

An integral fourth-order remainder controls all higher terms. If the
quadratic coefficient is twice odd and the cubic coefficient is even,
the evaluated polynomial has exactly one more factor of two than the
square of its nonzero even evaluation point.
-/

noncomputable section
namespace TaylorGalois.Tail
open Polynomial

theorem valuation_second_order_twice {f : ℤ[X]} {v z : ℤ}
    (hv : v ≠ 0) (he : (2 : ℤ) ∣ v) (h0 : f.coeff 0 = 0)
    (h1 : f.coeff 1 = 4*v*z) (h2 : ∃ a : ℤ, f.coeff 2 = 4*a+2)
    (h3 : (2 : ℤ) ∣ f.coeff 3) :
    f.eval v ≠ 0 ∧ padicValRat 2 ((f.eval v : ℤ) : ℚ) =
      2 * padicValRat 2 (v : ℚ) + 1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : X^4 ∣ f - C (f.coeff 1)*X - C (f.coeff 2)*X^2 -
      C (f.coeff 3)*X^3 := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    interval_cases i <;>
      simp only [coeff_sub, coeff_C_mul, coeff_X, coeff_X_pow, h0] <;> norm_num
  obtain ⟨g,hg⟩ := hd
  obtain ⟨b,hb⟩ := he
  obtain ⟨a,ha⟩ := h2
  obtain ⟨c,hc⟩ := h3
  let w : ℤ := 2*(z+a+b*c+b^2*g.eval v)+1
  have hval : f.eval v = 2*v^2*w := by
    have h := congrArg (fun f : ℤ[X] => f.eval v) hg
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_pow, h1, ha, hc] at h
    dsimp [w]
    rw [hb] at h ⊢
    linear_combination h
  have hw : (w : ZMod 2) = 1 := by
    simp [w, show (2 : ZMod 2) = 0 by decide]
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  have hw2 : ¬ (2 : ℤ) ∣ w := by
    intro h
    have hz := (CharP.intCast_eq_zero_iff (ZMod 2) 2 w).mpr h
    rw [hw] at hz
    exact one_ne_zero hz
  have hfw : f.eval v ≠ 0 := by
    rw [hval]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hv)) hw0
  refine ⟨hfw, ?_⟩
  rw [hval, Int.cast_mul, Int.cast_mul, Int.cast_pow,
    padicValRat.mul (mul_ne_zero (by norm_num) (pow_ne_zero _ (by exact_mod_cast hv)))
      (by exact_mod_cast hw0),
    padicValRat.mul (by norm_num) (pow_ne_zero _ (by exact_mod_cast hv)),
    padicValRat.pow]
  have htwo : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide : 1 < 2)
  norm_num only [Int.cast_ofNat]
  rw [htwo]
  simp only [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hw2, Int.ofNat_zero,
    add_zero]
  omega

end TaylorGalois.Tail
