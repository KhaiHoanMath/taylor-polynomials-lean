import TaylorGalois.RandomBonferroni
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# A finite Brun upper bound with its exact discrepancy error

This is the finite probability step of the polynomial upper-bound sieve.
The comparison model consists of independent Bernoulli events with arbitrary
parameters in [0,1]. No probabilistic approximation is assumed: every error
is the absolute difference of an actual intersection mass and its model.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 400000
namespace TaylorGalois.RandomPolynomial
open Finset
open scoped BigOperators Classical

variable {ι α Ω : Type*} [Fintype ι] [Fintype α] [Fintype Ω]

theorem eventMass_independent_restriction (w : ι → α → ℝ) (E : ι → α → Prop) :
    eventMass (fun a : ι → α => ∏ i, w i (a i)) (fun a => ∀ i, E i (a i)) =
      ∏ i, ∑ a, if E i a then w i a else 0 := by
  calc
    _ = ∑ a : ι → α, ∏ i, if E i (a i) then w i (a i) else 0 := by
      apply sum_congr rfl
      intro a _
      rw [Fintype.prod_ite_zero]
      by_cases ha : ∀ i, E i (a i)
      · simp only [if_pos ha]
      · simp only [if_neg ha]
    _ = _ := (Fintype.prod_sum (fun i a => if E i a then w i a else 0)).symm

/-- Product weights for independent Bernoulli variables. -/
def bernoulliMass (t : ι → ℝ) (a : ι → Bool) : ℝ :=
  ∏ i, if a i then t i else 1-t i

theorem bernoulliMass_nonneg {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1)
    (a : ι → Bool) : 0 ≤ bernoulliMass t a := by
  apply prod_nonneg
  intro i _
  split <;> simp_all

theorem bernoulliMass_intersection (t : ι → ℝ) (s : Finset ι) :
    eventMass (bernoulliMass t) (fun a => ∀ i ∈ s, a i = true) = ∏ i ∈ s, t i := by
  have hh := eventMass_independent_restriction
    (fun i (b : Bool) => if b then t i else 1-t i)
    (fun i b => i ∈ s → b = true)
  calc
    _ = _ := hh
    _ = ∏ i, if i ∈ s then t i else 1 := by
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ s <;> simp [hi]
    _ = _ := Fintype.prod_ite_mem s t

theorem bernoulliMass_avoid (t : ι → ℝ) (s : Finset ι) :
    eventMass (bernoulliMass t) (fun a => ∀ i ∈ s, a i ≠ true) = ∏ i ∈ s, (1-t i) := by
  have hh := eventMass_independent_restriction
    (fun i (b : Bool) => if b then t i else 1-t i)
    (fun i b => i ∈ s → b ≠ true)
  calc
    _ = _ := hh
    _ = ∏ i, if i ∈ s then 1-t i else 1 := by
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ s <;> simp [hi]
    _ = _ := Fintype.prod_ite_mem s (fun i => 1-t i)

/-- The elementary symmetric sum of the event parameters. -/
def elementaryWeight (s : Finset ι) (t : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ J ∈ s.powersetCard k, ∏ i ∈ J, t i

theorem bernoulliMass_moment (t : ι → ℝ) (s : Finset ι) (k : ℕ) :
    intersectionMoment (bernoulliMass t) s (fun i a => a i = true) k =
      elementaryWeight s t k := by
  unfold intersectionMoment elementaryWeight
  exact sum_congr rfl fun J _ => bernoulliMass_intersection t J

/-- The even truncated Euler product exceeds the full product by at most
the first omitted elementary symmetric sum. -/
theorem truncated_euler_le {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1)
    (s : Finset ι) (v : ℕ) :
    (∑ k ∈ range (2*v+1), (-1 : ℝ)^k * elementaryWeight s t k) ≤
      (∏ i ∈ s, (1-t i)) + elementaryWeight s t (2*v+1) := by
  have hh := bonferroni_lower (bernoulliMass_nonneg ht ht1) s (fun i a => a i = true) v
  simp_rw [bernoulliMass_moment] at hh
  rw [bernoulliMass_avoid,show 2*v+2 = (2*v+1)+1 by omega,sum_range_succ] at hh
  have hsign : (-1 : ℝ)^(2*v+1) = -1 := by simp [pow_add,pow_mul]
  rw [hsign,neg_one_mul] at hh
  linarith

/-- A finite upper-bound sieve for arbitrary nonnegative sample weights.
The complete error is expressed in actual intersection probabilities. -/
theorem brun_upper {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1)
    {c : ℝ} (hc : 0 ≤ c) (s : Finset ι) (E : ι → Ω → Prop) (v : ℕ) :
    eventMass w (fun x => ∀ i ∈ s, ¬ E i x) ≤
      c * ((∏ i ∈ s, (1-t i)) + elementaryWeight s t (2*v+1)) +
        ∑ k ∈ range (2*v+1), ∑ J ∈ s.powersetCard k,
          |eventMass w (fun x => ∀ i ∈ J, E i x) - c*(∏ i ∈ J, t i)| := by
  have hterm (a b : ℝ) (k : ℕ) : (-1 : ℝ)^k*a ≤ (-1 : ℝ)^k*b+|a-b| := by
    have h := le_abs_self ((-1 : ℝ)^k*(a-b))
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at h
    linarith
  calc
    _ ≤ ∑ k ∈ range (2*v+1), (-1 : ℝ)^k * intersectionMoment w s E k :=
      bonferroni_upper hw s E v
    _ ≤ c*(∑ k ∈ range (2*v+1), (-1 : ℝ)^k*elementaryWeight s t k) +
        ∑ k ∈ range (2*v+1), ∑ J ∈ s.powersetCard k,
          |eventMass w (fun x => ∀ i ∈ J, E i x)-c*(∏ i ∈ J, t i)| := by
      rw [mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro k _
      simp only [intersectionMoment,elementaryWeight,mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro J _
      nlinarith [hterm (eventMass w (fun x => ∀ i ∈ J, E i x)) (c*(∏ i ∈ J, t i)) k]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (truncated_euler_le ht ht1 s v) hc) le_rfl

end TaylorGalois.RandomPolynomial
