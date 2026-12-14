import TaylorGalois.SekiPrimorial

/-!
# An elementary primorial bound with a uniform rounding allowance

The three factorial-ratio steps used in `primorial_refined` also give
a bound valid in every degree. The additive allowance records the
rounding at the endpoints explicitly.
-/

namespace TaylorGalois.Primes
open Nat

theorem primorial_affine (N : ℕ) :
    primorial N ≤ 2 ^ (160 * N / 100 + 11000) := by
  let u := (N + 2399) / 2400
  let v := (u + 5) / 6
  let w := (v + 5) / 6
  have h₁ := High.primorial_step (show N ≤ 2400 * u by omega)
  have h₂ := High.primorial_step (show 400 * u ≤ 2400 * v by omega)
  have h₃ := High.primorial_step (show 400 * v ≤ 2400 * w by omega)
  have h₄ := primorial_le_four_pow (400 * w)
  rw [show 4 = (2 : ℕ)^2 by decide, ← pow_mul] at h₄
  refine h₁.trans ((Nat.mul_le_mul_right _ h₂).trans ?_)
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₃)).trans ?_
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₄))).trans ?_
  simp only [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end TaylorGalois.Primes
