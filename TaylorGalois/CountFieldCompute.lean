import TaylorGalois.CountFieldFormula

/-!
# Certified rational evaluation of the leading constant of Theorem C

Supply the signed squarefree classes of the field, encoded as pairs (i,e)
for (-1)^i e. The executable function below counts solutions of finite
congruences and uses integer square roots. Its output at precision N lies
below the true constant by at most 1/(N+1).
-/

namespace TaylorGalois.Binomial.CountField
open Finset

/-- Approximate h/(4√b√d) from below at scale k. -/
def piece (b d h k : ℕ) : ℚ :=
  (h : ℚ) * (Nat.sqrt (b*d*k^2) : ℚ) / (4*b*d*k)

private theorem root_estimate (b d k : ℕ) :
    0 ≤ √(b:ℝ)*√(d:ℝ)*k - (Nat.sqrt (b*d*k^2) : ℝ) ∧
    √(b:ℝ)*√(d:ℝ)*k - (Nat.sqrt (b*d*k^2) : ℝ) ≤ 1 := by
  let m := b*d*k^2
  have h₁ : (m.sqrt:ℝ)^2 ≤ m := by exact_mod_cast Nat.sqrt_le' m
  have h₂ : (m:ℝ) ≤ ((m.sqrt:ℝ) + 1)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' m).le
  have he : √(m:ℝ) = √(b:ℝ)*√(d:ℝ)*k := by
    unfold m
    push_cast
    rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  rw [← he]
  have hl := Real.sqrt_le_sqrt h₁
  rw [Real.sqrt_sq (by positivity)] at hl
  have hu := Real.sqrt_le_iff.mpr ⟨by positivity,h₂⟩
  exact ⟨sub_nonneg.mpr hl, sub_le_iff_le_add'.mpr hu⟩

theorem piece_error {b d h k : ℕ} (hb : 0 < b) (hd : 0 < d) (hk : 0 < k)
    (hh : h ≤ 4*b) :
    (h:ℝ)/(4*√(b:ℝ)*√(d:ℝ)) - piece b d h k ∈ Set.Icc (0:ℝ) (1/k) := by
  have hbr : 0 < (b:ℝ) := by positivity
  have hdr : 0 < (d:ℝ) := by positivity
  have hkr : 0 < (k:ℝ) := by positivity
  have he : (h:ℝ)/(4*√(b:ℝ)*√(d:ℝ)) - piece b d h k =
      (h:ℝ) * (√(b:ℝ)*√(d:ℝ)*k - (Nat.sqrt (b*d*k^2) : ℝ)) / (4*b*d*k) := by
    unfold piece
    push_cast
    field_simp
    ring_nf
    simp [Real.sq_sqrt hbr.le, Real.sq_sqrt hdr.le]
    ring
  rw [he]
  obtain ⟨hl,hu⟩ := root_estimate b d k
  refine ⟨div_nonneg (mul_nonneg (by positivity) hl) (by positivity),?_⟩
  rw [div_le_div_iff₀ (by positivity) hkr, one_mul]
  have hh' : (h:ℝ) ≤ 4*b*d := by
    exact_mod_cast hh.trans (Nat.le_mul_of_pos_right _ hd)
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (by positivity) hu).trans hh') hkr.le

/-- Executable rational approximation given the signed squarefree classes. -/
def approximate (W : Finset (ℕ × ℕ)) (a : ℤ) (b N : ℕ) : ℚ :=
  ∑ t ∈ W, piece b (part (a.natAbs*t.2)) (residueCount a b (reindex a t))
    (W.card*(N+1)+1)

theorem approximation_error (F : Type*) [Field F] [NumberField F]
    {a : ℤ} (ha : a ≠ 0) {b : ℕ} (hb : 0 < b) (N : ℕ) :
    constant F a b - approximate (classes F 1) a b N ∈ Set.Icc (0:ℝ) (1/((N:ℝ)+1)) := by
  let S := classes F 1
  let k := S.card*(N+1)+1
  have hk : 0 < k := Nat.succ_pos _
  let E := fun t : ℕ × ℕ =>
    (1 / (4*√(b:ℝ))) * ((residueCount a b (reindex a t) : ℝ) / √(part (a.natAbs*t.2))) -
      (piece b (part (a.natAbs*t.2)) (residueCount a b (reindex a t)) k : ℝ)
  have he (t : ℕ × ℕ) (ht : t ∈ S) : E t ∈ Set.Icc (0:ℝ) (1/k) := by
    have hd : 0 < part (a.natAbs*t.2) := Nat.pos_of_ne_zero
      (part_spec (Nat.mul_pos (Int.natAbs_pos.mpr ha)
        (Nat.pos_of_ne_zero (mem_classes.mp ht).2.2.1.ne_zero))).1.ne_zero
    have hh : residueCount a b (reindex a t) ≤ 4*b := by
      rw [residueCount_eq]
      exact count_le _ _
    unfold E
    rw [div_mul_div_comm, one_mul]
    exact piece_error hb hd hk hh
  rw [leading_formula F ha, mul_sum, approximate, Rat.cast_sum, ← sum_sub_distrib]
  change (∑ t ∈ S, E t) ∈ Set.Icc (0:ℝ) (1/((N:ℝ)+1))
  refine ⟨sum_nonneg fun t ht => (he t ht).1,?_⟩
  refine (sum_le_card_nsmul S E (1/(k:ℝ)) fun t ht => (he t ht).2).trans ?_
  rw [nsmul_eq_mul, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  unfold k
  push_cast
  linarith

end TaylorGalois.Binomial.CountField
