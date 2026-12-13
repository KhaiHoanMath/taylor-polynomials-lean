import TaylorGalois.SchinzelMirror
import TaylorGalois.SchinzelCoprime

/-!
# Passing Schinzel reciprocal rigidity to the quotient

The numerator has the factor X-1. Multiplication by this factor transports
reciprocal-product mates; its mirror is its negative, so cancellation
preserves the four trivial possibilities.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Schinzel
open Polynomial

private theorem mirror_X_sub_one : (X-1 : ℤ[X]).mirror = -(X-1) := by
  have ht : (X-1 : ℤ[X]).natTrailingDegree = 0 := by
    apply natTrailingDegree_eq_zero.mpr
    right
    norm_num
  rw [mirror, ht, pow_zero, mul_one, reverse]
  have hd : (X-1 : ℤ[X]).natDegree = 1 := by
    simpa only [C_1] using natDegree_X_sub_C (1 : ℤ)
  rw [hd, reflect_sub, reflect_one_X, reflect_one, pow_one]
  ring

/-- Reciprocal-product rigidity descends from the numerator to its quotient. -/
theorem quotient_rigidity {A k : ℕ} {f : ℤ[X]}
    (hf : f*(X-1) = numerator A k)
    (hN : ∀ H : ℤ[X], numerator A k*(numerator A k).mirror = H*H.mirror →
      H = numerator A k ∨ H = -numerator A k ∨
      H = (numerator A k).mirror ∨ H = -(numerator A k).mirror)
    (g : ℤ[X]) (hg : f*f.mirror = g*g.mirror) :
    g=f ∨ g= -f ∨ g=f.mirror ∨ g= -f.mirror := by
  have hmul := mate_mul hg (X-1)
  rw [hf] at hmul
  have hn : (X-1 : ℤ[X]) ≠ 0 := by
    simpa only [C_1] using X_sub_C_ne_zero (1 : ℤ)
  rcases hN (g*(X-1)) hmul with h | h | h | h
  · left
    apply mul_right_cancel₀ hn
    rw [hf]
    exact h
  · right; left
    apply mul_right_cancel₀ hn
    rw [neg_mul, hf]
    exact h
  · right; right; right
    apply mul_right_cancel₀ hn
    rw [← hf, mirror_mul_of_domain, mirror_X_sub_one, mul_neg, ← neg_mul] at h
    exact h
  · right; right; left
    apply mul_right_cancel₀ hn
    rw [← hf, mirror_mul_of_domain, mirror_X_sub_one, mul_neg, neg_neg] at h
    exact h

/-- The final abstract step in Schinzel's proof. -/
theorem quotient_irreducible_of_mates {A k : ℕ} {f : ℤ[X]}
    (hA : 3 ≤ A) (hk : 0 < k) (hkA : k < A)
    (hc : A.Coprime k) (hf : f*(X-1) = numerator A k)
    (hN : ∀ H : ℤ[X], numerator A k*(numerator A k).mirror = H*H.mirror →
      H = numerator A k ∨ H = -numerator A k ∨
      H = (numerator A k).mirror ∨ H = -(numerator A k).mirror) :
    Irreducible f := by
  apply irreducible_of_mirror
  · intro hu
    have hf0 : f ≠ 0 := hu.ne_zero
    have hX : (X-1 : ℤ[X]) ≠ 0 := by
      simpa only [C_1] using X_sub_C_ne_zero (1 : ℤ)
    have hd := congrArg Polynomial.natDegree hf
    rw [natDegree_mul hf0 hX, natDegree_eq_zero_of_isUnit hu,
      numerator_degree hk hkA] at hd
    have hdX : (X-1 : ℤ[X]).natDegree = 1 := by
      simpa only [C_1] using natDegree_X_sub_C (1 : ℤ)
    rw [hdX] at hd
    omega
  · exact quotient_rigidity hf hN
  · exact signedQuotient_isRelPrime_mirror hA hk hkA hc hf

end TaylorGalois.Schinzel
