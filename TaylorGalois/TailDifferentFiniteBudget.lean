import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A bounded exceptional local-degree contribution to the different. -/

noncomputable section
namespace TaylorGalois.Tail
open Finset
open scoped Classical

theorem different_sum_of_bounded_exception (p : ℕ) {ι : Type*}
    (T U : Finset ι) (hU : U ⊆ T) (e f d : ι → ℕ) {n c : ℕ}
    (hpos : ∀ Q ∈ U, 0 < f Q)
    (hdegree : ∑ Q ∈ T, e Q*f Q=n)
    (hsmall : ∑ Q ∈ U, e Q*f Q ≤ c)
    (hgood : ∀ Q ∈ T \ U, d Q ≤ e Q)
    (hdiff : ∀ Q ∈ U, d Q ≤ e Q+e Q*padicValNat p (e Q)-1) :
    ∑ Q ∈ T, d Q*f Q ≤ n+c^2 := by
  have hb (Q : ι) (hQ : Q ∈ U) : d Q*f Q ≤ (c+1)*(e Q*f Q) := by
    have heQ : e Q ≤ c := by
      apply (Nat.le_mul_of_pos_right _ (hpos Q hQ)).trans
      exact (Finset.single_le_sum (fun R _ => Nat.zero_le (e R*f R)) hQ).trans hsmall
    have hv : padicValNat p (e Q) ≤ c :=
      ((padicValNat_le_nat_log (e Q)).trans (Nat.log_le_self _ _)).trans heQ
    have hd := (hdiff Q hQ).trans (Nat.sub_le _ 1)
    have hd' : d Q ≤ (c+1)*e Q := by
      have hm := Nat.mul_le_mul_left (e Q) hv
      nlinarith
    simpa only [mul_assoc] using Nat.mul_le_mul_right (f Q) hd'
  have hs : ∑ Q ∈ U, d Q*f Q ≤ (c+1)*(∑ Q ∈ U, e Q*f Q) := by
    calc
      _ ≤ ∑ Q ∈ U, (c+1)*(e Q*f Q) := Finset.sum_le_sum hb
      _ = _ := by rw [← Finset.mul_sum]
  have hg : ∑ Q ∈ T \ U, d Q*f Q ≤ ∑ Q ∈ T \ U, e Q*f Q := by
    apply Finset.sum_le_sum
    intro Q hQ
    exact Nat.mul_le_mul_right (f Q) (hgood Q hQ)
  have hd := Finset.sum_sdiff (f := fun Q => d Q*f Q) hU
  have he := Finset.sum_sdiff (f := fun Q => e Q*f Q) hU
  rw [hdegree] at he
  have hm := Nat.mul_le_mul_left c hsmall
  nlinarith [show c^2 = c*c from pow_two c]

end TaylorGalois.Tail
