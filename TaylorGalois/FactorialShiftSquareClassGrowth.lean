import TaylorGalois.FactorialShiftPolylogDominance
import TaylorGalois.FactorialShiftSquareClassCount

/-!
# Positive-density consecutive products have more than logarithmically many classes

The exact fiber-power estimate is incompatible with a fixed logarithmic
upper bound on the number of square classes of a positive-density set.
This arithmetic comparison uses integer powers throughout.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Mittag.SquareClassFibers
open Finset Filter
open scoped Classical

theorem eventually_many_productClasses (s h d C k : ℕ) (hh : 0 < h) :
    ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ,
      S ⊆ Icc 0 X → X ≤ d*S.card →
      C*(Nat.log 2 X+1)^k < (S.image (productClass s h)).card := by
  let F := 2^((4*h)*2^(4*h))*h.factorial
  let A := d^(4*h)*C^(4*h)*F*2^(3*h)
  filter_upwards [PolylogDominance.eventually_log_power_lt A (k*(4*h)),
    eventually_ge_atTop (s+h), eventually_gt_atTop 0] with X hlog hX hn0
  intro S hS hcard
  by_contra hnot
  have hclass : (S.image (productClass s h)).card ≤ C*(Nat.log 2 X+1)^k := by omega
  have hc := distinct_productClasses_power s h X S hh hS
  have hcut : X^(4*h) ≤ d^(4*h)*S.card^(4*h) := by
    simpa only [mul_pow] using Nat.pow_le_pow_left hcard (4*h)
  have hheight : (X+s+h)^(3*h) ≤ (2*X)^(3*h) :=
    Nat.pow_le_pow_left (by omega) _
  have hbound : X^(4*h) ≤ (A*(Nat.log 2 X+1)^(k*(4*h)))*X^(3*h) := by
    calc
      _ ≤ d^(4*h)*((S.image (productClass s h)).card^(4*h)*
          (F*(X+s+h)^(3*h))) := hcut.trans (Nat.mul_le_mul_left _ hc)
      _ ≤ d^(4*h)*((C*(Nat.log 2 X+1)^k)^(4*h)*(F*(2*X)^(3*h))) := by
        apply Nat.mul_le_mul_left
        exact Nat.mul_le_mul (Nat.pow_le_pow_left hclass _)
          (Nat.mul_le_mul_left _ hheight)
      _ = _ := by
        dsimp [A]
        simp only [mul_pow,←pow_mul]
        ring
  have hexp : X^(4*h) = X^h*X^(3*h) := by
    rw [←pow_add]
    congr 1
    omega
  rw [hexp] at hbound
  have hpow : X^h ≤ A*(Nat.log 2 X+1)^(k*(4*h)) :=
    Nat.le_of_mul_le_mul_right hbound (pow_pos hn0 (3*h))
  have hself : X ≤ X^h := by
    simpa using Nat.pow_le_pow_right hn0 (show 1 ≤ h by omega)
  exact (hself.trans hpow).not_gt hlog

end TaylorGalois.Mittag.SquareClassFibers
