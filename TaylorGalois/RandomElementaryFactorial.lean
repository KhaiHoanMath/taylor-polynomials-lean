import TaylorGalois.RandomBrunEuler
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Sharp elementary-symmetric moment bounds

The factorial bound k! e_k(t) ≤ (sum t)^k is proved by insertion and the
first two nonnegative terms of a binomial expansion. It retains the sharp
mean in the factor-count upper tail, unlike a fixed-base exponential bound.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 400000
namespace TaylorGalois.RandomPolynomial
open Finset
open scoped BigOperators Classical

variable {A : Type*}

theorem elementaryWeight_succ_insert {s : Finset A} {a : A} (ha : a ∉ s)
    (t : A → ℝ) (k : ℕ) :
    elementaryWeight (insert a s) t (k+1) =
      elementaryWeight s t (k+1)+t a*elementaryWeight s t k := by
  have hnot (J : Finset A) (hJ : J ⊆ s) : a ∉ J := fun hh => ha (hJ hh)
  have hdis : Disjoint (s.powersetCard (k+1)) ((s.powersetCard k).image (insert a)) := by
    apply disjoint_left.mpr
    intro J hJ hJi
    obtain ⟨H,_,rfl⟩ := mem_image.mp hJi
    exact ha ((mem_powersetCard.mp hJ).1 (mem_insert_self _ _))
  have hinj : Set.InjOn (insert a) (s.powersetCard k : Set (Finset A)) := by
    intro J hJ H hH he
    have hh := congrArg (fun T : Finset A => T.erase a) he
    simpa [hnot J (mem_powersetCard.mp hJ).1,hnot H (mem_powersetCard.mp hH).1] using hh
  unfold elementaryWeight
  rw [powersetCard_succ_insert ha,sum_union hdis,sum_image hinj,mul_sum]
  congr 1
  apply sum_congr rfl
  intro J hJ
  exact prod_insert (hnot J (mem_powersetCard.mp hJ).1)

private theorem first_two_binomial_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    x^(k+1)+(k+1 : ℝ)*y*x^k ≤ (x+y)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
    have ht : 0 ≤ (k+1 : ℝ)*y*y*x^k := by positivity
    simp only [pow_succ,Nat.cast_add,Nat.cast_one] at ih hh ⊢
    nlinarith only [hh,ht]

theorem elementaryWeight_factorial_le (s : Finset A) {t : A → ℝ}
    (ht : ∀ a, 0 ≤ t a) (k : ℕ) :
    (k.factorial : ℝ)*elementaryWeight s t k ≤ (∑ a ∈ s, t a)^k := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [elementaryWeight]
    | succ k =>
      have he : (∅ : Finset A).powersetCard (k+1) = ∅ :=
        powersetCard_eq_empty.mpr (by simp)
      simp [elementaryWeight,he]
  | @insert a s ha ih =>
    cases k with
    | zero => simp [elementaryWeight]
    | succ k =>
      rw [elementaryWeight_succ_insert ha,sum_insert ha]
      have hk := ih k
      have hks := ih (k+1)
      have hmul := mul_le_mul_of_nonneg_left hk
        (mul_nonneg (by positivity : (0 : ℝ) ≤ k+1) (ht a))
      have hf : ((k+1).factorial : ℝ) = (k+1)*(k.factorial : ℝ) := by
        simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      have hbin := first_two_binomial_le (x := ∑ b ∈ s, t b)
        (sum_nonneg (fun b _ => ht b)) (ht a) k
      rw [hf] at hks ⊢
      rw [add_comm (t a)]
      nlinarith only [hks,hmul,hbin]

theorem elementaryWeight_le_power_div_factorial (s : Finset A) {t : A → ℝ}
    (ht : ∀ a, 0 ≤ t a) (k : ℕ) :
    elementaryWeight s t k ≤ (∑ a ∈ s, t a)^k/(k.factorial : ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast k.factorial_pos : (0 : ℝ) < k.factorial)).mpr
  simpa only [mul_comm] using elementaryWeight_factorial_le s ht k

end TaylorGalois.RandomPolynomial
