import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite weighted Bonferroni inequalities

These inequalities are proved for actual finite weighted events.  Their
application to divisibility events is the inclusion-exclusion step in the
polynomial Brun sieve of Bary-Soroker, Koukoulopoulos and Kozma, Section 8,
https://arxiv.org/abs/2007.14567.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 300000
namespace TaylorGalois.RandomPolynomial
open Finset
open scoped BigOperators Classical

variable {Ω ι : Type*} [Fintype Ω]

/-- The mass of an event in a finite weighted sample space. -/
def eventMass (w : Ω → ℝ) (E : Ω → Prop) : ℝ :=
  ∑ x, if E x then w x else 0

theorem eventMass_nonneg {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (E : Ω → Prop) :
    0 ≤ eventMass w E := sum_nonneg fun x _ => by split <;> simp_all

theorem eventMass_mono {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    {E F : Ω → Prop} (h : ∀ x, E x → F x) : eventMass w E ≤ eventMass w F := by
  apply sum_le_sum
  intro x _
  by_cases he : E x
  · simp [he,h x he]
  · simp only [he,if_false]
    split <;> simp_all

/-- A factorial intersection moment, indexed by subsets without repetitions. -/
def intersectionMoment (w : Ω → ℝ) (s : Finset ι) (E : ι → Ω → Prop) (k : ℕ) : ℝ :=
  ∑ J ∈ s.powersetCard k, eventMass w (fun x => ∀ i ∈ J, E i x)

theorem intersectionMoment_eq_choose (w : Ω → ℝ) (s : Finset ι)
    (E : ι → Ω → Prop) (k : ℕ) :
    intersectionMoment w s E k =
      ∑ x, w x * (((s.filter fun i => E i x).card.choose k : ℕ) : ℝ) := by
  unfold intersectionMoment eventMass
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have he : (s.powersetCard k).filter (fun J => ∀ i ∈ J, E i x) =
      (s.filter fun i => E i x).powersetCard k := by
    ext J
    simp only [mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨hJ,hk⟩,hE⟩
      exact ⟨fun i hi => mem_filter.mpr ⟨hJ hi,hE i hi⟩,hk⟩
    · rintro ⟨hJ,hk⟩
      exact ⟨⟨fun i hi => (mem_filter.mp (hJ hi)).1,hk⟩,
        fun i hi => (mem_filter.mp (hJ hi)).2⟩
  calc
    _ = ∑ _J ∈ (s.powersetCard k).filter (fun J => ∀ i ∈ J, E i x), w x := by
      rw [sum_filter]
      apply sum_congr rfl
      intro J _
      by_cases hJ : ∀ i ∈ J, E i x
      · simp only [if_pos hJ]
      · simp only [if_neg hJ]
    _ = _ := by rw [he,sum_const,card_powersetCard,nsmul_eq_mul,mul_comm]

private theorem alternating_choose_even (n v : ℕ) :
    (if n = 0 then 1 else 0 : ℝ) ≤
      ∑ k ∈ range (2*v+1), (-1 : ℝ)^k * (n.choose k : ℝ) := by
  cases n with
  | zero =>
      rw [sum_range_succ']
      simp
  | succ n =>
      have he := Int.alternating_sum_range_choose_eq_choose (n := n) (m := 2*v)
      have he' : (∑ k ∈ range (2*v+1), (-1 : ℝ)^k * ((n+1).choose k : ℝ)) =
          (n.choose (2*v) : ℝ) := by
        have hh := congrArg (fun x : ℤ => (x : ℝ)) he
        simpa only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
          Int.cast_natCast,pow_mul,even_two,Even.neg_pow,one_pow,one_mul] using hh
      rw [if_neg (Nat.succ_ne_zero n),he']
      positivity

private theorem alternating_choose_odd (n v : ℕ) :
    (∑ k ∈ range (2*v+2), (-1 : ℝ)^k * (n.choose k : ℝ)) ≤
      (if n = 0 then 1 else 0 : ℝ) := by
  cases n with
  | zero =>
      rw [sum_range_succ']
      simp
  | succ n =>
      have he := Int.alternating_sum_range_choose_eq_choose (n := n) (m := 2*v+1)
      have he' : (∑ k ∈ range (2*v+2), (-1 : ℝ)^k * ((n+1).choose k : ℝ)) =
          -(n.choose (2*v+1) : ℝ) := by
        have hh := congrArg (fun x : ℤ => (x : ℝ)) he
        simpa only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
          Int.cast_natCast,pow_add,pow_mul,even_two,Even.neg_pow,one_pow,pow_one,
          one_mul,neg_one_mul] using hh
      rw [if_neg (Nat.succ_ne_zero n),he']
      exact neg_nonpos.mpr (Nat.cast_nonneg _)

theorem bonferroni_upper {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (s : Finset ι) (E : ι → Ω → Prop) (v : ℕ) :
    eventMass w (fun x => ∀ i ∈ s, ¬ E i x) ≤
      ∑ k ∈ range (2*v+1), (-1 : ℝ)^k * intersectionMoment w s E k := by
  simp_rw [intersectionMoment_eq_choose,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  have hzero : (s.filter fun i => E i x).card = 0 ↔ ∀ i ∈ s, ¬ E i x := by
    simp only [card_eq_zero,filter_eq_empty_iff]
  have hh := mul_le_mul_of_nonneg_left
    (alternating_choose_even (s.filter fun i => E i x).card v) (hw x)
  rw [mul_sum] at hh
  convert hh using 1
  · by_cases he : ∀ i ∈ s, ¬ E i x
    · simp only [if_pos he,if_pos (hzero.mpr he),mul_one]
    · simp only [if_neg he,if_neg (fun h => he (hzero.mp h)),mul_zero]
  · apply sum_congr rfl
    intro k _
    ring

theorem bonferroni_lower {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (s : Finset ι) (E : ι → Ω → Prop) (v : ℕ) :
    (∑ k ∈ range (2*v+2), (-1 : ℝ)^k * intersectionMoment w s E k) ≤
      eventMass w (fun x => ∀ i ∈ s, ¬ E i x) := by
  simp_rw [intersectionMoment_eq_choose,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  have hzero : (s.filter fun i => E i x).card = 0 ↔ ∀ i ∈ s, ¬ E i x := by
    simp only [card_eq_zero,filter_eq_empty_iff]
  have hh := mul_le_mul_of_nonneg_left
    (alternating_choose_odd (s.filter fun i => E i x).card v) (hw x)
  rw [mul_sum] at hh
  convert hh using 1
  · apply sum_congr rfl
    intro k _
    ring
  · by_cases he : ∀ i ∈ s, ¬ E i x
    · simp only [if_pos he,if_pos (hzero.mpr he),mul_one]
    · simp only [if_neg he,if_neg (fun h => he (hzero.mp h)),mul_zero]

end TaylorGalois.RandomPolynomial
