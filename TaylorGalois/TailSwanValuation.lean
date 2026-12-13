import TaylorGalois.TailSwanRational
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Valuation of Swan's two terms

At every prime where the terms have distinct valuations this determines
the exact discriminant exponent of the quotient.
-/

namespace TaylorGalois.Tail.Swan
open Polynomial

variable {A s t p : ℕ} [Fact p.Prime] {a b : ℚ} {Q : ℚ[X]}

/-- Contribution to the valuation of n^n. -/
def weight (p n : ℕ) : ℤ := n * padicValRat p n

theorem valuation (hs : 0 < s) (ht : 0 < t) (hc : s.Coprime t)
    (hA : A = s+t) (ha : a ≠ 0) (hb : b ≠ 0)
    (hQ : 0 < Q.natDegree) (he : Q*(X-1) = threeTerm A s a b)
    (hne : weight p A + t * padicValRat p b ≠
      weight p t + weight p s + A * padicValRat p a) :
    Q.discr ≠ 0 ∧ 2 * padicValRat p (Q.eval 1) + padicValRat p Q.discr =
      ((s-1:ℕ):ℤ) * padicValRat p b + min (weight p A + t * padicValRat p b)
        (weight p t + weight p s + A * padicValRat p a) := by
  have hApos : 0 < A := by omega
  let x := (A:ℚ)^A * b^t
  let y := (-1:ℚ)^A * (t:ℚ)^t * (s:ℚ)^s * a^A
  let u := (-1:ℚ)^(A*(A-1)/2)*b^(s-1)
  have hx : x ≠ 0 := mul_ne_zero (pow_ne_zero A (by positivity)) (pow_ne_zero t hb)
  have hy : y ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ (by norm_num)) (by positivity)) (by positivity)) (pow_ne_zero _ ha)
  have hu : u ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hb)
  have vx : padicValRat p x = weight p A + t * padicValRat p b := by
    unfold x weight
    rw [padicValRat.mul (by positivity) (pow_ne_zero _ hb),padicValRat.pow,padicValRat.pow]
  have vy : padicValRat p y = weight p t + weight p s + A * padicValRat p a := by
    have h₁ : (-1:ℚ)^A ≠ 0 := pow_ne_zero _ (by norm_num)
    have h₂ := mul_ne_zero h₁ (by positivity : (t:ℚ)^t ≠ 0)
    unfold y weight
    rw [padicValRat.mul (mul_ne_zero h₂ (by positivity)) (pow_ne_zero _ ha),
      padicValRat.mul h₂ (by positivity),padicValRat.mul h₁ (by positivity)]
    simp only [padicValRat.pow,padicValRat.neg,padicValRat.one,mul_zero,zero_add]
  have vu : padicValRat p u = ((s-1:ℕ):ℤ) * padicValRat p b := by
    unfold u
    rw [padicValRat.mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hb)]
    simp only [padicValRat.pow,padicValRat.neg,padicValRat.one,mul_zero,zero_add]
  have hv : padicValRat p x ≠ padicValRat p y := by rw [vx,vy];exact hne
  have hn : x-y ≠ 0 := sub_ne_zero.mpr (fun h => hv (congrArg (padicValRat p) h))
  have hd : padicValRat p (x-y) = min (padicValRat p x) (padicValRat p y) := by
    rw [sub_eq_add_neg] at hn ⊢
    rw [padicValRat.add_eq_min hn hx (neg_ne_zero.mpr hy) (by rwa [padicValRat.neg]),
      padicValRat.neg]
  have H : (Q.eval 1)^2 * Q.discr = u * (x-y) := swan_quotient hs ht hc hA hQ he
  have h₀ : (Q.eval 1)^2 * Q.discr ≠ 0 := H.symm ▸ mul_ne_zero hu hn
  have h := congrArg (padicValRat p) H
  rw [padicValRat.mul (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀),
    padicValRat.mul hu hn,padicValRat.pow,Nat.cast_ofNat,vu,hd,vx,vy] at h
  exact ⟨right_ne_zero_of_mul h₀,h⟩

end TaylorGalois.Tail.Swan
