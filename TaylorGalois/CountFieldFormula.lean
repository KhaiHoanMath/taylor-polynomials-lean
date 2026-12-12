import TaylorGalois.CountFieldAsymptotic

/-!
# Leading coefficient from the signed squarefree representatives

Pairs `(i,e)` in `classes F 1` represent the signed integer `δ = (-1)^i e`.
For each such representative exactly one sign gives `δ σ a > 0`, and the
positive squarefree part of that integer is `part (|a| e)`. The change of
index is an involution. Thus the list of classes can be supplied once for
the field, independently of the parameter.
-/

open Finset
namespace TaylorGalois.Binomial.CountField

variable {a : ℤ} {k : ℕ × ℕ} {m e t : ℕ}

private theorem factor_bounded (hm : 0 < m) :
    ∃ e : ℕ, Squarefree e ∧ ∃ t ≤ m, 0 < t ∧ m = e*t^2 := by
  obtain ⟨e,t,he,ht,h⟩ := factor_exists hm
  refine ⟨e, he, t, ?_, ht, h⟩
  exact Nat.le_of_dvd hm ⟨e*t,by rw [h]; ring⟩

/-- Computable positive squarefree part, with value zero at zero. -/
def part (m : ℕ) : ℕ := if hm : 0 < m then Nat.find (factor_bounded hm) else 0

theorem part_spec (hm : 0 < m) : Squarefree (part m) ∧ ∃ t : ℕ, 0 < t ∧ m = part m*t^2 := by
  rw [part, dif_pos hm]
  obtain ⟨he,v,_,hv,h⟩ := Nat.find_spec (factor_bounded hm)
  exact ⟨he,v,hv,h⟩

theorem part_eq (he : Squarefree e) (ht : 0 < t) (h : m = e*t^2) : part m = e := by
  have hm : 0 < m := h.symm ▸ Nat.mul_pos (Nat.pos_of_ne_zero he.ne_zero) (pow_pos ht _)
  obtain ⟨hd,v,hv,h'⟩ := part_spec hm
  exact factor_unique hd he hv (h'.symm.trans h)

theorem part_twice (hm : 0 < m) (he : Squarefree e) :
    part (m*part (m*e)) = e := by
  obtain ⟨hd,v,hv,hv'⟩ := part_spec (Nat.mul_pos hm (Nat.pos_of_ne_zero he.ne_zero))
  obtain ⟨hg,w,hw,hw'⟩ := part_spec (Nat.mul_pos hm (Nat.pos_of_ne_zero hd.ne_zero))
  refine factor_unique hg he (Nat.mul_pos hw hv) (w := m) ?_
  rw [mul_pow, ← mul_assoc, ← hw', mul_assoc, ← hv']
  ring

/-- Half the residue of the degrees corresponding to a signed representative. -/
def signIndex (a : ℤ) (i : ℕ) : ℕ := if 0 < a then i else 1-i

theorem signIndex_le (a : ℤ) {i : ℕ} (hi : i ≤ 1) : signIndex a i ≤ 1 := by
  unfold signIndex
  split <;> omega

theorem signIndex_twice (a : ℤ) {i : ℕ} (hi : i ≤ 1) :
    signIndex a (signIndex a i) = i := by
  unfold signIndex
  split <;> omega

theorem signIndex_eq (a : ℤ) {i : ℕ} (hi : i ≤ 1) :
    (-1:ℤ)^signIndex a i * a = (-1:ℤ)^i * |a| := by
  unfold signIndex
  split
  · rename_i h
    rw [abs_of_pos h]
  · rename_i h
    rw [abs_of_nonpos (le_of_not_gt h)]
    interval_cases i <;> simp

def reindex (a : ℤ) (k : ℕ × ℕ) : ℕ × ℕ :=
  (signIndex a k.1,part (a.natAbs*k.2))

theorem reindex_twice (ha : a ≠ 0) (hi : k.1 ≤ 1) (he : Squarefree k.2) :
    reindex a (reindex a k) = k :=
  Prod.ext (signIndex_twice a hi) (part_twice (Int.natAbs_pos.mpr ha) he)

theorem reindex_class (F : Type*) [Field F] [CharZero F]
    (ha : a ≠ 0) (hi : k.1 ≤ 1) (he : Squarefree k.2) :
    Class F a (reindex a k) ↔ Class F 1 k := by
  obtain ⟨hd,v,hv,hv'⟩ := part_spec
    (Nat.mul_pos (Int.natAbs_pos.mpr ha) (Nat.pos_of_ne_zero he.ne_zero))
  have h : (-1:ℤ)^signIndex a k.1*a*((part (a.natAbs*k.2)):ℤ)*(v:ℤ)^2 =
      (-1:ℤ)^k.1*1*(k.2:ℤ)*a^2 := by
    have h' := congrArg (Nat.cast : ℕ → ℤ) hv'
    push_cast at h'
    rw [signIndex_eq a hi,mul_assoc,← h']
    rw [show (-1:ℤ)^k.1*|a| *(|a| *k.2) = (-1:ℤ)^k.1*1*k.2*|a|^2 by ring, sq_abs]
  have h' := congrArg (Int.cast : ℤ → F) h
  push_cast at h'
  have hs : IsSquare ((-1:F)^signIndex a k.1 * a * part (a.natAbs*k.2)) ↔
      IsSquare ((-1:F)^k.1 * (↑(1:ℤ):F) * k.2) := by
    rw [Int.cast_one, ← isSquare_mul_sq (Nat.cast_ne_zero.mpr hv.ne' : (v:F) ≠ 0),
      h',isSquare_mul_sq (Int.cast_ne_zero.mpr ha : (a:F) ≠ 0)]
  exact ⟨fun h => ⟨one_ne_zero, hi, he, hs.mp h.2.2.2⟩,
    fun h => ⟨ha, signIndex_le a hi, hd, hs.mpr h.2.2.2⟩⟩

theorem classes_image (F : Type*) [Field F] [NumberField F] (ha : a ≠ 0) :
    classes F a = (classes F 1).image (reindex a) := by
  ext k
  simp only [mem_image, mem_classes]
  constructor
  · intro h
    have hh := reindex_twice ha h.2.1 h.2.2.1
    have hs := (part_spec (Nat.mul_pos (Int.natAbs_pos.mpr ha)
      (Nat.pos_of_ne_zero h.2.2.1.ne_zero))).1
    exact ⟨reindex a k, (reindex_class F (k := reindex a k) ha (signIndex_le a h.2.1) hs).mp
      (hh.symm ▸ h), hh⟩
  · rintro ⟨l,hl,rfl⟩
    exact (reindex_class F ha hl.2.1 hl.2.2.1).mpr hl

/-- Executable count of residue solutions for a specified signed class. -/
def residueCount (a : ℤ) (b : ℕ) (k : ℕ × ℕ) : ℕ :=
  ((Icc 1 (4*b)).filter (fun v : ℕ => 4*(b:ℤ) ∣
    (k.2:ℤ)*(v:ℤ)^2 - (a + b*((2*k.1:ℕ):ℤ)))).card

theorem residueCount_eq (a : ℤ) (b : ℕ) (k : ℕ × ℕ) :
    residueCount a b k = count (congruence a b k) (4*b) := by
  unfold residueCount count congruence
  congr 2

/-- Precisely the sum over `W_F` in §4.6. A signed squarefree input
`δ = (-1)^i e` contributes with `r = 2*signIndex a i` and
`d = part (|a| e)`. -/
theorem leading_formula (F : Type*) [Field F] [NumberField F] (ha : a ≠ 0) (b : ℕ) :
    constant F a b = 1 / (4*√b) * ∑ k ∈ classes F 1,
      (residueCount a b (reindex a k) : ℝ) / √(part (a.natAbs*k.2)) := by
  rw [constant, classes_image F ha, sum_image, mul_sum]
  · refine sum_congr rfl fun k _ => ?_
    rw [term,residueCount_eq]
    change _ / (4*√b*√(part (a.natAbs*k.2))) = _
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · intro k hk l hl h
    have hc := mem_classes.mp hk
    have hd := mem_classes.mp hl
    exact (reindex_twice ha hc.2.1 hc.2.2.1).symm.trans
      ((congrArg (reindex a) h).trans (reindex_twice ha hd.2.1 hd.2.2.1))

theorem classes_rat : classes ℚ 1 = {(0,1)} := by
  have h : (0,1) ∈ classes ℚ 1 := mem_classes.mpr ⟨by decide, by decide,
    squarefree_one, 1, by norm_num⟩
  have hc := card_classes ℚ 1
  rw [Module.finrank_self] at hc
  exact eq_of_subset_of_card_le (singleton_subset_iff.mpr h) (by simpa using hc) |>.symm

theorem leading_rat (ha : a ≠ 0) (b : ℕ) :
    constant ℚ a b = residueCount a b (signIndex a 0,part a.natAbs) /
      (4*√b*√(part a.natAbs)) := by
  rw [constant,classes_image ℚ ha, classes_rat,image_singleton,sum_singleton,term]
  simp [reindex, residueCount_eq]

end TaylorGalois.Binomial.CountField
