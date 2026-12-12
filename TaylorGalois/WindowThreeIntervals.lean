import TaylorGalois.WindowPrimeLower
import TaylorGalois.SekiPrimorial
import TaylorGalois.WindowThree

/-!
# Quantitative prime windows modulo three

The cumulative character bound applied at both endpoints bounds the
square of the interval product. Using the primorial estimates at the
respective endpoints leaves enough room for both the full and the
short windows without estimates for real logarithms.
-/

namespace TaylorGalois.Primes
open Nat Finset

private def onThree (r a b : ℕ) :=
  ∏ p ∈ (Ioc a b).filter (fun p => p.Prime ∧ p%3 = r), p

private theorem onThree_split (r : ℕ) {a b : ℕ} (hab : a ≤ b) :
    onThree r 0 b = onThree r 0 a * onThree r a b := by
  unfold onThree
  rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) hab, Finset.filter_union]
  apply prod_union
  exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (Ioc_disjoint_Ioc_of_le le_rfl)


private theorem interval_three {a b t r : ℕ} (ha : 2^80 ≤ a) (hab : a ≤ b)
    (hr : r = 1 ∨ r = 2)
    (ht : 133*b/1000 + (133*a/1000 + 160*a/100 + 2*t) ≤ 131*b/100) :
    2^t < onThree r a b := by
  have hb := ha.trans hab
  have h₁ : primorial b ≤ 2^(133*b/1000) * (onThree r 0 b)^2 := (cumulative_three hb hr).1
  have h₂ : (onThree r 0 a)^2 ≤ 2^(133*a/1000) * primorial a := (cumulative_three ha hr).2
  by_contra! h
  rw [onThree_split r hab, mul_pow] at h₁
  have h₃ := h₂.trans (Nat.mul_le_mul_left _ (primorial_refined (N := a) (by omega)))
  have h₄ := h₁.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul h₃ (Nat.pow_le_pow_left h 2)))
  rw [← pow_mul, Nat.mul_comm t, ← pow_add, ← pow_add, ← pow_add] at h₄
  exact (prime_lower hb).not_ge (h₄.trans (Nat.pow_le_pow_right (by decide) ht))

/-- Prime product for either nonzero residue modulo three in the long window. -/
theorem window_three {n : ℕ} (hn : 2^80 ≤ n) (r : ℕ) (hr : r = 1 ∨ r = 2) :
    2^(85*n/100) <
      ∏ p ∈ (Ioc (101*n/100) (299*n/100)).filter (fun p => p.Prime ∧ p%3=r), p :=
  interval_three (a := 101*n/100) (b := 299*n/100) (t := 85*n/100)
    (by omega) (by omega) hr (by omega)

/-- The shorter window still has an exponentially large prime product. -/
theorem window_three_short {n : ℕ} (hn : 2^80 ≤ n) (r : ℕ) (hr : r = 1 ∨ r = 2) :
    2^(n/1024) <
      ∏ p ∈ (Ioc (101*n/100) (1494*n/1000)).filter (fun p => p.Prime ∧ p%3=r), p :=
  interval_three (a := 101*n/100) (b := 1494*n/1000) (t := n/1024)
    (by omega) (by omega) hr (by omega)

end TaylorGalois.Primes
