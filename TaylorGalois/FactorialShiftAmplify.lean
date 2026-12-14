import TaylorGalois.SieveAmplify

set_option Elab.async false

/-!
# Character amplification on an arbitrary finite test set

The correlation theorem already supplies the second moment at any
integer cutoff. A finite set of common character-one values therefore
gives a bound for the number of distinct signed squarefree parameters.
-/

namespace TaylorGalois.Sieve
open Finset

theorem character_set_moment {D : Finset ℤ} {A : Finset ℕ} {R N : ℕ}
    (hd : ∀ d ∈ D, Squarefree d ∧ d.natAbs ≤ R)
    (hA : A ⊆ range N)
    (hc : ∀ d ∈ D, ∀ a ∈ A, chi d a = 1) :
    A.card * D.card^2 ≤ D.card * (N + D.card * (16 * R^2)) := by
  have hi : (A.card : ℤ) * (D.card : ℤ)^2 ≤
      D.card * ((N : ℤ) + D.card * (16 * (R : ℤ)^2)) := by
    calc
      _ = ∑ i ∈ A, (∑ d ∈ D, chi d i)^2 := by
        have he : ∀ i ∈ A, (∑ d ∈ D, chi d i)^2 = (D.card : ℤ)^2 := by
          intro i hi
          rw [sum_congr rfl (fun d h => hc d h i hi)]
          simp
        rw [sum_congr rfl he]
        simp
      _ ≤ ∑ i ∈ range N, (∑ d ∈ D, chi d i)^2 :=
        sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := chi_second_moment hd N
  exact_mod_cast hi

/-- The main term absorbs the complete-period correlation error once
the test-set lower bound exceeds twice that error. -/
theorem class_bound_of_test_set {D : Finset ℤ} {A : Finset ℕ} {R N C L : ℕ}
    (hd : ∀ d ∈ D, Squarefree d ∧ d.natAbs ≤ R)
    (hA : A ⊆ range N)
    (hc : ∀ d ∈ D, ∀ a ∈ A, chi d a = 1)
    (hL : L ≤ C * A.card) (hdom : 32 * C * R^2 ≤ L) :
    L * D.card ≤ 2 * C * N := by
  have hm := character_set_moment hd hA hc
  have ha : L * D.card^2 ≤ C * (D.card * (N + D.card * (16 * R^2))) := by
    calc
      _ ≤ (C * A.card) * D.card^2 := Nat.mul_le_mul_right _ hL
      _ = C * (A.card * D.card^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left C hm
  by_cases hz : D.card = 0
  · simp [hz]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hz)
  nlinarith only [ha, Nat.mul_le_mul_right (D.card^2) hdom]

/-- A lower bound for the available primes converts a power-amplified
estimate into a logarithmic power bound for the character family. -/
theorem class_bound_of_power_amplification {D : Finset ℤ} {B C K n k P : ℕ}
    (hn : 0 < n)
    (hp : n ≤ K * (Nat.log 2 n + 1) * P)
    (ha : P^k * D.card ≤ 2 * C * ((B+1)*n)^k) :
    D.card ≤ 2 * C * ((B+1)*K*(Nat.log 2 n+1))^k := by
  have hpos : 0 < P := Nat.pos_of_ne_zero fun h => by simp [h] at hp; omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hpos k)
  rw [mul_comm D.card]
  refine ha.trans ?_
  rw [mul_assoc (2*C), ← mul_pow, mul_assoc (B+1), mul_assoc (B+1)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hp) _)

end TaylorGalois.Sieve
