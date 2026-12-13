import TaylorGalois.SchinzelSupport
import Mathlib.Algebra.Polynomial.Mirror
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.ZMod.Basic

/-!
A list formulation of the mod-two coefficient calculation used in
Schinzel's six-term support argument (1962, with correction 1964).
-/

namespace TaylorGalois.Schinzel
open Polynomial

noncomputable def sumPowers (l : List ℕ) : (ZMod 2)[X] :=
  (l.map (fun i => X^i)).sum

@[simp] theorem sumPowers_nil : sumPowers [] = 0 := rfl

@[simp] theorem sumPowers_cons (a : ℕ) (l : List ℕ) :
    sumPowers (a::l) = X^a + sumPowers l := rfl

@[simp] theorem sumPowers_append (l r : List ℕ) :
    sumPowers (l++r) = sumPowers l + sumPowers r := by
  simp [sumPowers]

/-- Coefficients count repeated exponents, reduced modulo two. -/
theorem coeff_sumPowers (l : List ℕ) (t : ℕ) :
    (sumPowers l).coeff t = (l.count t : ZMod 2) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [sumPowers_cons,coeff_add,coeff_X_pow,ih,List.count_cons,beq_iff_eq]
    by_cases h : a = t
    · subst a
      simp [Nat.cast_add,add_comm]
    · simp [h,Ne.symm h]

theorem X_pow_mul_sumPowers (a : ℕ) (l : List ℕ) :
    X^a * sumPowers l = sumPowers (l.map (fun i => a+i)) := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [sumPowers_cons,List.map_cons,mul_add,ih,← pow_add]

theorem sumPowers_mul (l r : List ℕ) :
    sumPowers l * sumPowers r =
      sumPowers (l.flatMap (fun i => r.map (fun j => i+j))) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [sumPowers_cons,add_mul,ih,X_pow_mul_sumPowers,List.flatMap_cons,sumPowers_append]

/-- An upper-half autocorrelation coefficient counts positive differences. -/
theorem coeff_product_sumPowers (l : List ℕ) {A t : ℕ} (ht : 0 < t)
    (hl : ∀ v ∈ l, v ≤ A) :
    (sumPowers l * sumPowers (l.map (fun v => A-v))).coeff (A+t) =
      ((l.flatMap (fun u => l.map (fun v => u-v))).count t : ZMod 2) := by
  rw [sumPowers_mul,coeff_sumPowers]
  congr 1
  simp only [List.count_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u hu
  simp only [Function.comp_apply,List.map_map,List.count_eq_countP,List.countP_map]
  apply List.countP_congr
  intro v hv
  simp only [Function.comp_apply,beq_iff_eq]
  have hvA := hl v hv
  omega

/-- The two orientations of each positive pair occur separately. -/
theorem count_six_differences {a b c d A t : ℕ} (_ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hdA : d < A) (ht : 0 < t) (htA : t < A) :
    (([0,a,b,c,d,A] : List ℕ).flatMap
      (fun u => ([0,a,b,c,d,A] : List ℕ).map (fun v => u-v))).count t =
      (distances a b c d A).count t := by
  simp only [List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,
    List.count_append,List.count_cons,List.count_nil,distances,beq_iff_eq,
    Nat.sub_self,Nat.sub_zero,Nat.zero_sub]
  simp (disch := omega) only [if_neg,Nat.sub_eq_zero_of_le]
  ac_rfl

/-- The product identity modulo two gives precisely the support parity hypothesis. -/
theorem evenCounts_of_binary_product {a b c d A : ℕ} (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hdA : d < A)
    (hp : sumPowers [0,a,b,c,d,A] *
        sumPowers ([0,a,b,c,d,A].map (fun v => A-v)) = (X^A+1)*(X^A+1)) :
    EvenCounts (distances a b c d A) := by
  have hbound : ∀ v ∈ distances a b c d A, 0 < v ∧ v < A := by
    intro v hv
    simp only [distances,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  intro t
  by_cases ht : 0 < t
  · by_cases htA : t < A
    · apply ZMod.natCast_eq_zero_iff_even.mp
      have h := congrArg (fun p : (ZMod 2)[X] => p.coeff (A+t)) hp
      rw [coeff_product_sumPowers _ ht (by
        intro v hv
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
        rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> omega),
        count_six_differences ha hab hbc hcd hdA ht htA] at h
      rw [h]
      simp only [add_mul,mul_add,mul_one,one_mul,← pow_add,coeff_add,coeff_X_pow,coeff_one]
      simp (disch := omega) only [if_neg]
      norm_num
    · have hn : t ∉ distances a b c d A := fun h => htA (hbound t h).2
      simp [List.count_eq_zero.mpr hn]
  · have hn : t ∉ distances a b c d A := fun h => ht (hbound t h).1
    simp [List.count_eq_zero.mpr hn]

end TaylorGalois.Schinzel
