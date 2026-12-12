import Mathlib.FieldTheory.Separable
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose
import Mathlib.Tactic.GCongr

/-!
# Hutchinson's criterion for normalized segments

For a positive sequence satisfying the strict inequality
`4 * a j * a (j+2) < (a (j+1))^2`, the degree-`n` segment
beginning at any `r` splits over the reals with simple negative roots.
We locate one root between each pair of adjacent test points. The sign
estimate at a fixed test point is uniform in the truncation degree.
-/

noncomputable section

namespace TaylorGalois.Hutchinson

open Finset Polynomial

/-- A normalized segment of degree `n`, starting at the coefficient `a r`. -/
def segment (a : ℕ → ℝ) (r n : ℕ) : ℝ[X] :=
  ∑ j ∈ range (n + 1), C (a (r+j)) * X ^ j

/-- Test radii for the alternating signs, with the origin included. -/
def radius (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => 2 * a j / a (j + 1)

variable {a : ℕ → ℝ}

@[simp] theorem radius_zero : radius a 0 = 0 := rfl

theorem radius_succ_pos (ha : ∀ j, 0 < a j) (j : ℕ) : 0 < radius a (j + 1) :=
  div_pos (mul_pos (by norm_num) (ha j)) (ha _)

theorem radius_growth (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2) (j : ℕ) :
    4 * radius a j < radius a (j + 1) := by
  cases j with
  | zero => simpa using radius_succ_pos ha 0
  | succ i =>
    simp only [radius]
    rw [← mul_div_assoc, div_lt_div_iff₀ (ha _) (ha _)]
    linarith [hc i]

theorem radius_mono (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2) :
    StrictMono (radius a) := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  linarith [radius_growth ha hc j, radius_succ_pos ha j]

theorem eval_segment (r n : ℕ) (x : ℝ) :
    (segment a r n).eval x = ∑ j ∈ range (n + 1), a (r+j) * x ^ j := by
  simp only [segment, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]

@[simp] theorem eval_segment_zero (r n : ℕ) : (segment a r n).eval 0 = a r := by
  rw [eval_segment, sum_range_succ']
  simp

/-- On the rising side, the signed partial sum lies between zero and the last term. -/
private lemma rising_sum (b : ℕ → ℝ) (k : ℕ)
    (hb : ∀ i, 0 ≤ b i) (h : ∀ i, i < k → b i ≤ b (i+1)) :
    0 ≤ (-1 : ℝ)^k * (∑ i ∈ range (k+1), (-1 : ℝ)^i * b i) ∧
    (-1 : ℝ)^k * (∑ i ∈ range (k+1), (-1 : ℝ)^i * b i) ≤ b k := by
  induction k with
  | zero => simp [hb]
  | succ k ih =>
    obtain ⟨h₁, h₂⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    rw [sum_range_succ _ (k+1), mul_add, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
        pow_succ]
    constructor <;> linarith [h k (by omega)]

/-- On the falling side, an alternating sum starting with a positive term
lies between zero and its first term. -/
private lemma falling_sum (b : ℕ → ℝ) (m : ℕ)
    (hb : ∀ i, 0 ≤ b i) (h : ∀ i, b (i+1) ≤ b i) :
    0 ≤ (∑ i ∈ range m, (-1 : ℝ)^i * b i) ∧
    (∑ i ∈ range m, (-1 : ℝ)^i * b i) ≤ b 0 := by
  induction m generalizing b with
  | zero => simp [hb]
  | succ m ih =>
    obtain ⟨h₁, h₂⟩ := ih (fun i => b (i+1)) (fun _ => hb _) (fun _ => h _)
    rw [sum_range_succ']
    simp only [pow_succ, mul_neg_one, neg_mul, sum_neg_distrib, pow_zero, one_mul]
    constructor <;> linarith [h 0]

private lemma signed_sum_lower (b : ℕ → ℝ) (k n : ℕ) (hkn : k + 1 ≤ n)
    (hb : ∀ i, 0 ≤ b i) (hl : ∀ i, i < k → b i ≤ b (i+1))
    (hr : ∀ i, k+1 ≤ i → b (i+1) ≤ b i) :
    b (k+1) - b k - b (k+2) ≤
      (-1 : ℝ)^(k+1) * ∑ i ∈ range (n+1), (-1 : ℝ)^i * b i := by
  have h₁ := (rising_sum b k hb hl).2
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  have h₂ := (falling_sum (fun i => b (k+2+i)) m (fun _ => hb _)
    (fun i => hr (k+2+i) (by omega))).2
  rw [show k + 1 + m + 1 = k + 2 + m by omega, sum_range_add, sum_range_succ _ (k+1)]
  have tail : (-1 : ℝ)^(k+1) * (∑ i ∈ range m, (-1 : ℝ)^(k+2+i) * b (k+2+i)) =
      -(∑ i ∈ range m, (-1 : ℝ)^i * b (k+2+i)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_add _ (k+2) i, pow_succ _ (k+1), ← mul_assoc, ← mul_assoc, ← mul_assoc,
        ← mul_pow, neg_one_mul, neg_neg, one_pow]
    ring
  rw [mul_add, tail, mul_add, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    pow_succ]
  linarith

private lemma ratio_step (ha : ∀ j, 0 < a j) (x : ℝ) (j : ℕ) :
    radius a (j+1) * (a (j+1) * x^(j+1)) = 2 * x * (a j * x^j) := by
  rw [radius, pow_succ]
  have h := (ha (j+1)).ne'
  field_simp

/-- A lower bound independent of the degree of the truncation. -/
theorem sign_margin (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, k ≤ n →
      c ≤ (-1 : ℝ)^k * (segment a 0 n).eval (-radius a k) := by
  cases k with
  | zero => exact ⟨a 0, ha _, by simp⟩
  | succ k =>
    let x := radius a (k+1)
    have hx : 0 < x := radius_succ_pos ha _
    let b := fun i => a i * x^i
    have hb : ∀ i, 0 < b i := fun i => mul_pos (ha i) (pow_pos hx _)
    have hs : ∀ j, radius a (j+1) * b (j+1) = 2 * x * b j := ratio_step ha x
    have hl : ∀ i, i < k → b i ≤ b (i+1) := by
      intro i hi
      have h : radius a (i+1) ≤ x := (radius_mono ha hc).monotone (by omega)
      apply le_of_mul_le_mul_left _ hx
      nlinarith only [hs i, mul_le_mul_of_nonneg_right h (hb (i+1)).le, mul_pos hx (hb i)]
    have hr : ∀ i, k+1 ≤ i → b (i+1) ≤ b i := by
      intro i hi
      have h : 4 * x < radius a (i+1) :=
        (radius_growth ha hc (k+1)).trans_le ((radius_mono ha hc).monotone (by omega))
      apply le_of_mul_le_mul_left _ hx
      nlinarith only [hs i, mul_lt_mul_of_pos_right h (hb (i+1)), mul_pos hx (hb i)]
    have heq : b (k+1) = 2 * b k := by
      apply mul_left_cancel₀ hx.ne'
      exact (hs k).trans (by ring)
    have hh : 2 * b (k+2) < b (k+1) := by
      apply lt_of_mul_lt_mul_left _ hx.le
      have h : 4 * x < radius a (k+2) := radius_growth ha hc (k+1)
      linarith only [hs (k+1), mul_lt_mul_of_pos_right h (hb (k+2))]
    refine ⟨b (k+1) - b k - b (k+2), by linarith, fun n hn => ?_⟩
    rw [eval_segment]
    have heval : (∑ j ∈ range (n+1), a (0+j) * (-radius a (k+1)) ^ j) =
        ∑ j ∈ range (n+1), (-1 : ℝ)^j * b j := by
      refine sum_congr rfl fun i _ => ?_
      rw [Nat.zero_add, neg_pow, mul_left_comm]
    rw [heval]
    exact signed_sum_lower b k n hn (fun i => (hb i).le) hl hr

/-- The negative interval between test points of indices `k+1` and `k`. -/
def gap (a : ℕ → ℝ) (k : ℕ) : Set ℝ :=
  Set.Ioo (-radius a (k+1)) (-radius a k)

theorem gap_negative (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2) {k : ℕ} {y : ℝ}
    (hy : y ∈ gap a k) : y < 0 := by
  have : radius a 0 ≤ radius a k := (radius_mono ha hc).monotone (Nat.zero_le _)
  simpa using hy.2.trans_le (neg_le_neg this)

theorem gap_ordered (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2) {i j : ℕ} {y z : ℝ}
    (hi : i < j) (hy : y ∈ gap a i) (hz : z ∈ gap a j) : z < y :=
  hz.2.trans ((neg_le_neg ((radius_mono ha hc).monotone hi)).trans_lt hy.1)

/-- A sign change forces a zero in the *open* interval. -/
theorem root_in_gap (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2)
    {f : ℝ → ℝ} (hf : Continuous f) {k : ℕ}
    (h₁ : 0 < (-1 : ℝ)^k * f (-radius a k))
    (h₂ : 0 < (-1 : ℝ)^(k+1) * f (-radius a (k+1))) :
    ∃ x ∈ gap a k, f x = 0 := by
  let g : ℝ → ℝ := fun x => (-1 : ℝ)^k * f x
  have hg : Continuous g := continuous_const.mul hf
  have h₀ : -radius a (k+1) ≤ -radius a k :=
    neg_le_neg ((radius_mono ha hc).monotone k.le_succ)
  have h : (0 : ℝ) ∈ Set.Ioo (g (-radius a (k+1))) (g (-radius a k)) := by
    refine ⟨?_, h₁⟩
    simpa [pow_succ, g] using h₂
  obtain ⟨x, hx, hx'⟩ := intermediate_value_Ioo h₀ hg.continuousOn h
  exact ⟨x, hx, (mul_eq_zero.mp hx').resolve_left (pow_ne_zero _ (by norm_num))⟩

/-- The roots as an ordered family. Indexing by natural numbers also makes
the description suitable for products over `range n`. -/
theorem roots_in_gaps (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2) (n : ℕ) :
    ∃ x : ℕ → ℝ, (∀ i < n, x i ∈ gap a i) ∧
      (segment a 0 n).roots = (range n).val.map x ∧
      (segment a 0 n).natDegree = n ∧ (segment a 0 n).Splits ∧ (segment a 0 n).Separable := by
  classical
  let p := segment a 0 n
  have hp : p ≠ 0 := by
    intro he
    have : 0 < p.eval 0 := by simpa [p] using ha 0
    simp [he] at this
  have hsgn : ∀ i, i ≤ n → 0 < (-1 : ℝ)^i * p.eval (-radius a i) := by
    intro i hi
    obtain ⟨c, h₁, h₂⟩ := sign_margin ha hc i
    exact h₁.trans_le (h₂ n hi)
  have hex : ∀ i : ℕ, ∃ x : ℝ, i < n → x ∈ gap a i ∧ p.eval x = 0 := by
    intro i
    by_cases hi : i < n
    · obtain ⟨x, hx, hz⟩ := root_in_gap ha hc p.continuous (hsgn i hi.le) (hsgn _ hi)
      exact ⟨x, fun _ => ⟨hx, hz⟩⟩
    · exact ⟨0, fun h => False.elim (hi h)⟩
  choose x hx using hex
  have hinj : Set.InjOn x ↑(range n) := by
    intro i hi j hj e
    have h₁ := (hx i (mem_range.mp hi)).1
    have h₂ := (hx j (mem_range.mp hj)).1
    rcases lt_trichotomy i j with h|h|h
    · exact ((gap_ordered ha hc h h₁ h₂).ne e.symm).elim
    · exact h
    · exact ((gap_ordered ha hc h h₂ h₁).ne e).elim
  let s := (range n).image x
  have hs : s.val.card = n :=
    (card_image_iff.mpr hinj).trans (card_range n)
  have hsub : s.val ≤ p.roots := by
    apply val_le_iff_val_subset.mpr
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (show y ∈ s from hy)
    exact (mem_roots hp).mpr (hx i (mem_range.mp hi)).2
  have hdeg : p.natDegree ≤ n := by
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (mem_range.mp hi))
  have he : p.roots = s.val := (Multiset.eq_of_le_of_card_le hsub
    ((p.card_roots'.trans hdeg).trans_eq hs.symm)).symm
  have hd : p.natDegree = n := hdeg.antisymm (by simpa [he, hs] using p.card_roots')
  have hsplit : p.Splits := splits_iff_card_roots.mpr (by rw [he, hs, hd])
  refine ⟨x, fun i hi => (hx i hi).1, ?_, hd, hsplit, ?_⟩
  · exact he.trans (Finset.image_val_of_injOn hinj)
  · apply (nodup_roots_iff_of_splits hp hsplit).mp
    exact he.symm ▸ s.nodup

/-- Finite part of the strict Hutchinson criterion. For the manuscript's
segment `f_{r,s}`, take `n = s-r`. -/
theorem segment_roots (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2) (r n : ℕ) :
    (segment a r n).natDegree = n ∧ (segment a r n).Splits ∧
    (segment a r n).Separable ∧ ∀ x ∈ (segment a r n).roots, x < 0 := by
  let b := fun i => a (r+i)
  have hb : ∀ j, 0 < b j := fun j => ha _
  have hd : ∀ j, 4 * b j * b (j+2) < b (j+1)^2 := by
    intro j
    simpa only [b, Nat.add_assoc] using hc (r+j)
  have he : segment a r n = segment b 0 n := by simp [segment, b]
  rw [he]
  obtain ⟨x, hx, heq, hdeg, hs, hsep⟩ := roots_in_gaps hb hd n
  refine ⟨hdeg, hs, hsep, fun y hy => ?_⟩
  rw [heq] at hy
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hy
  exact gap_negative hb hd (hx i (mem_range.mp hi))

end TaylorGalois.Hutchinson
