import TaylorGalois.SieveTriples

/-!
# A cubic character amplification estimate

If every signed squarefree parameter in D is a quadratic residue at every
prime of P, the second moment over a cubic interval is large on the products
of triples from P. Each off-diagonal pair costs at most one period of the
product character. This proves a logarithmic-cube bound for the number of
admissible parameters without a large sieve inequality.
-/

namespace TaylorGalois.Sieve
open Finset

private theorem diagonal_le (d : ℤ) (M : ℕ) :
    (∑ i ∈ range M, chi d i * chi d i) ≤ M := by
  calc
    _ ≤ ∑ _ ∈ range M, (1:ℤ) := by
      refine sum_le_sum fun i _ => ?_
      have ⟨hl,hu⟩ := abs_le.mp (chi_abs d i)
      nlinarith
    _ = _ := by simp

theorem chi_second_moment {D : Finset ℤ} {R : ℕ}
    (hd : ∀ d ∈ D, Squarefree d ∧ d.natAbs ≤ R) (M : ℕ) :
    (∑ i ∈ range M, (∑ d ∈ D, chi d i)^2) ≤
      D.card * ((M:ℤ) + D.card * (16 * (R:ℤ)^2)) := by
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm]
  refine le_trans (b := ∑ _ ∈ D, ((M:ℤ) + D.card * (16 * (R:ℤ)^2))) ?_ (by simp [sq])
  refine sum_le_sum fun d hd' => ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ e ∈ D, ((if d = e then (M:ℤ) else 0) + 16 * (R:ℤ)^2) := by
      refine sum_le_sum fun e he' => ?_
      split
      · subst e
        exact (diagonal_le d M).trans (le_add_of_nonneg_right (by positivity))
      · rename_i hne
        rw [zero_add]
        refine (correlation (hd _ hd').1 (hd _ he').1 hne M).trans ?_
        rw [sq, ← mul_assoc]
        gcongr
        · exact (hd _ hd').2
        · exact (hd _ he').2
    _ = _ := by simp [sum_add_distrib, hd']

theorem amplify {D : Finset ℤ} {P : Finset ℕ} {R H : ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p < H)
    (hd : ∀ d ∈ D, Squarefree d ∧ d.natAbs ≤ R)
    (hc : ∀ d ∈ D, ∀ p ∈ P, chi d p = 1) :
    P.card^3 * D.card^2 ≤ 6 * (D.card * (H^3 + D.card * (16 * R^2))) := by
  have hi : (↑(triples P).card:ℤ) * (D.card:ℤ)^2 ≤
      D.card * ((↑(H^3:ℕ):ℤ) + D.card * (16 * (R:ℤ)^2)) := by
    calc
      _ = ∑ i ∈ triples P, (∑ d ∈ D, chi d i)^2 := by
        have he : ∀ i ∈ triples P, (∑ d ∈ D, chi d i)^2 = (D.card:ℤ)^2 := by
          intro i hx
          rw [sum_congr rfl (fun d h => chi_triples (hc d h) hx)]
          simp
        rw [sum_congr rfl he]
        simp
      _ ≤ ∑ i ∈ range (H^3), (∑ d ∈ D, chi d i)^2 :=
        sum_le_sum_of_subset_of_nonneg (triples_subset fun p h => (hp p h).2)
          (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := chi_second_moment hd _
  calc
    _ ≤ 6 * (triples P).card * D.card^2 :=
      Nat.mul_le_mul_right _ (card_triples fun p h => (hp p h).1)
    _ ≤ _ := by
      rw [mul_assoc]
      apply Nat.mul_le_mul_left
      exact_mod_cast hi

/-- An elementary substitute for a quadratic large sieve in the range
of the signed square classes attached to the reciprocal rows. -/
theorem class_bound {D : Finset ℤ} {P : Finset ℕ} {A B K n : ℕ} (hn : 0 < n)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ B*n) (hd : ∀ d ∈ D, Squarefree d ∧ d.natAbs ≤ A*n)
    (hc : ∀ d ∈ D, ∀ p ∈ P, chi d p = 1)
    (hk : n ≤ K*(Nat.log 2 n+1)*P.card) (hl : 192*(A*n)^2 ≤ P.card^3) :
    D.card ≤ 12*((B+1)*K*(Nat.log 2 n+1))^3 := by
  have hpos : 0 < P.card := Nat.pos_of_ne_zero fun h => by simp [h] at hk; omega
  by_cases hz : D.card = 0
  · simp [hz]
  have h := amplify (H := (B+1)*n)
    (fun p h => ⟨(hp p h).1, (hp p h).2.trans_lt (by rw [add_mul, one_mul]; omega)⟩) hd hc
  have h' : P.card^3 * D.card ≤ 12*((B+1)*n)^3 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hz)
    nlinarith only [h, Nat.mul_le_mul_right (D.card^2) hl]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hpos 3)
  rw [mul_comm D.card]
  refine h'.trans ?_
  rw [mul_assoc 12, ← mul_pow, mul_assoc (B+1), mul_assoc (B+1)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hk) _)

end TaylorGalois.Sieve
