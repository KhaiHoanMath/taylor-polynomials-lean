import TaylorGalois.CountFieldGalois
import TaylorGalois.CountFieldRational
import TaylorGalois.PrimeSupplyThreshold

/-!
# Consequences for the binomial family

The discriminant estimate gives an unconditional count for the trivial
sign character, and a lower bound on the exceptional group count. An
elementary upper bound uses only the field degree. For actual groups its
hypothesis is alternating containment starting at the stated threshold.
-/

open Finset Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace TaylorGalois.Binomial.CountField

open PrimeSupply

variable {F : Type*} [Field F] [NumberField F] {a : ℤ} {b : ℕ} {P : ℕ → Prop} {c : ℝ}

/-- Positive leading coefficient is equivalent to arbitrarily large solutions. -/
theorem SqrtCount.unbounded_iff (h : SqrtCount P c) (hc : 0 ≤ c) :
    (∀ N : ℕ, ∃ n ≥ N, P n) ↔ 0 < c := by
  rw [lt_iff_le_and_ne,and_iff_right hc,ne_comm,Ne,h.zero_iff hc,eventually_atTop]
  push Not
  rfl

theorem count_le_count_of_imp {Q : ℕ → Prop} (h : ∀ n, P n → Q n) (X : ℕ) :
    count P X ≤ count Q X := by
  apply card_le_card
  intro n hn
  exact mem_filter.mpr ⟨(mem_filter.mp hn).1,h n (mem_filter.mp hn).2⟩

theorem SqrtCount.lower (h : SqrtCount P c) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, c/2 * √X ≤ (count P X:ℝ) := by
  obtain ⟨C,hC⟩ := h
  have hs : Tendsto (fun n : ℕ => √n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(hs.const_mul_atTop (show 0 < c/2 by positivity)).eventually
    (eventually_ge_atTop C)] with X hX
  change C ≤ c/2 * √X at hX
  linarith [(abs_le.mp (hC X)).1]

/-- This counts the trivial sign character of the actual Galois image in
all degrees, regardless of irreducibility or alternating containment. -/
theorem sqrtCount_sign (F : Type*) [Field F] [NumberField F]
    (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) :
    SqrtCount (fun n => Central.image (B ((a:F)/b) n) ≤ Central.alt (B ((a:F)/b) n))
      (constant F a b) := by
  apply (sqrtCount_discr F ha hb).congr
  have hs := admissible_rat F (by omega) (nonintegral ha hb)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (Central.image_le_alt_iff _ (separable_B hs n) (by rw [natDegree_B hs]; exact hn)).symm

/-- Whenever the coefficient is positive, the non-symmetric count is at
least a positive multiple of `√X` for all large `X`. -/
theorem exceptional_lower (ha : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hc : 0 < constant F a b) :
    ∀ᶠ X : ℕ in atTop, constant F a b/2 * √X ≤ (count (exceptional F a b) X:ℝ) := by
  let P (n : ℕ) := 2 ≤ n ∧ Central.image (B ((a:F)/b) n) ≤ Central.alt (B ((a:F)/b) n)
  have h : SqrtCount P (constant F a b) := by
    apply (sqrtCount_sign F ha hb).congr
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact (and_iff_right hn).symm
  have he (n : ℕ) (hn : P n) : exceptional F a b n := by
    have hs := admissible_rat F (by omega) (nonintegral ha hb)
    intro he
    apply alt_ne_top _ (separable_B hs n) (by rw [natDegree_B hs]; exact hn.1)
    exact top_unique (he ▸ hn.2)
  filter_upwards [h.lower hc] with X hX
  exact hX.trans (Nat.cast_le.mpr (count_le_count_of_imp he X))

theorem positive_exceptional_lower (F : Type*) [Field F] [NumberField F]
    (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) (hp : 0 < a) :
    ∀ᶠ X : ℕ in atTop, constant F a b/2 * √X ≤ (count (exceptional F a b) X:ℝ) :=
  exceptional_lower ha hb (constant_pos F hp (by omega))

theorem test_card_bound (F : Type*) [Field F] [NumberField F]
    (ha : a ≠ 0) (hb : 0 < b) (X : ℕ) :
    count (test F a b) X ≤ Module.finrank ℚ F * Nat.sqrt (a.natAbs + b*X) := by
  rw [count_test F ha]
  let E := Nat.sqrt (a.natAbs + b*X)
  have ht (k : ℕ × ℕ) (hk : k ∈ classes F a) : count (pattern a b k) X ≤ E := by
    have hc := mem_classes.mp hk
    rw [count_pattern a hb hc.2.1 (Nat.pos_of_ne_zero hc.2.2.1.ne_zero)]
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    apply Nat.sqrt_le_sqrt
    refine (Nat.div_le_self _ _).trans ?_
    rw [← Int.natCast_mul]
    omega
  refine (sum_le_sum ht).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_classes F a)

theorem test_of_threshold (F : Type*) [Field F] [NumberField F]
    (hb : 2 ≤ b) {n : ℕ} (hn : threshold F a b 0 ≤ n) (h : criterion F a b n) :
    test F a b n := by
  have hn' := (threshold_spec F hb le_rfl hn).1
  unfold bound at hn'
  have hbn := Nat.mul_le_mul_right n hb
  refine ⟨h.1,?_,h.2⟩
  rw [← Int.natCast_mul]
  omega

private theorem upper_of_test (F : Type*) [Field F] [NumberField F]
    (ha : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hp : ∀ n ≥ threshold F a b 0, P n → test F a b n) (X : ℕ) :
    count P X ≤ threshold F a b 0 - 1 + Module.finrank ℚ F * Nat.sqrt (a.natAbs + b*X) := by
  let N := threshold F a b 0
  have hs : (Icc 1 X).filter P ⊆ Icc 1 (N-1) ∪ (Icc 1 X).filter (test F a b) := by
    intro n hn
    obtain ⟨hi,h⟩ := mem_filter.mp hn
    rcases lt_or_ge n N with hN | hN
    · exact mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,by omega⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,hp n hN h⟩)
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  rw [Nat.card_Icc, Nat.add_sub_cancel]
  exact Nat.add_le_add_left (test_card_bound F (fun h => nonintegral ha hb (by simp [h]))
    (by omega) X) _

/-- A numerical bound on square discriminants independent of the
discriminant of the number field beyond the initial threshold. -/
theorem discr_upper (F : Type*) [Field F] [NumberField F]
    (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) (X : ℕ) :
    count (fun n => IsSquare (B ((a:F)/b) n).discr) X ≤
      threshold F a b 0 - 1 + Module.finrank ℚ F * Nat.sqrt (a.natAbs + b*X) := by
  apply upper_of_test F ha hb _ X
  intro n hn hs
  obtain ⟨hn',hu⟩ := threshold_spec F hb le_rfl hn
  rw [Nat.floor_zero] at hn'
  exact test_of_threshold F hb hn ((square_discr_iff F ha hb hn' hu).mp hs)

/-- The same numerical bound on non-symmetric groups, given alternating
containment from the paper's threshold. -/
theorem exceptional_upper (ha : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hg : ∀ n ≥ threshold F a b 0, Central.alt (B ((a:F)/b) n) ≤ Central.image (B ((a:F)/b) n))
    (X : ℕ) :
    count (exceptional F a b) X ≤
      threshold F a b 0 - 1 + Module.finrank ℚ F * Nat.sqrt (a.natAbs + b*X) := by
  apply upper_of_test F ha hb _ X
  intro n hn hs
  obtain ⟨hn',hu⟩ := threshold_spec F hb le_rfl hn
  rw [Nat.floor_zero] at hn'
  exact test_of_threshold F hb hn (by_contra fun h =>
    hs ((classification ha hb hn' hu (hg n hn)).2.mpr h))

theorem rational_pos_iff (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) :
    0 < constant ℚ a b ↔ 0 < a ∨ GoodNegative a.natAbs b := by
  have ha0 : a ≠ 0 := fun h => nonintegral ha hb (by simp [h])
  have hp : 0 < part a.natAbs := Nat.pos_of_ne_zero (part_spec (Int.natAbs_pos.mpr ha0)).1.ne_zero
  rw [rational_formula ha hb]
  split
  · rename_i h
    exact iff_of_true (by positivity) h
  · rename_i h
    exact iff_of_false (lt_irrefl _) h

theorem rational_discr_unbounded_iff (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) :
    (∀ N : ℕ, ∃ n ≥ N, IsSquare (B ((a:ℚ)/b) n).discr) ↔
      0 < a ∨ GoodNegative a.natAbs b :=
  ((sqrtCount_discr ℚ ha hb).unbounded_iff (constant_nonneg ℚ a b)).trans
    (rational_pos_iff ha hb)

theorem rational_alternating_unbounded_iff (ha : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hg : LowerBound ℚ a b) :
    (∀ N : ℕ, ∃ n ≥ N, Central.image (B ((a:ℚ)/b) n) = Central.alt (B ((a:ℚ)/b) n)) ↔
      0 < a ∨ GoodNegative a.natAbs b := by
  have h : SqrtCount (fun n => Central.image (B ((a:ℚ)/b) n) = Central.alt (B ((a:ℚ)/b) n))
      (constant ℚ a b) := by
    apply (sqrtCount_exceptional ha hb hg).congr
    filter_upwards [eventually_classification ha hb hg] with n hn
    rw [exceptional,ne_eq,hn.2,not_not,hn.1]
  exact (h.unbounded_iff (constant_nonneg ℚ a b)).trans (rational_pos_iff ha hb)

end TaylorGalois.Binomial.CountField
