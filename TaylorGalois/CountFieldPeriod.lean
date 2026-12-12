import TaylorGalois.CountFieldTest

/-!
# Exact endpoint corrections

The parameter `v` lives in a single interval of integers and satisfies a
quadratic congruence. Counting complete residue systems and retaining the
two incomplete pieces gives an identity valid for every cutoff, even when
the affine numerator at the cutoff is negative.
-/

open Finset
open scoped Classical
noncomputable section
namespace TaylorGalois.Binomial.CountField

variable {a : ℤ} {b : ℕ} {k : ℕ × ℕ}

/-- Number of parameters in an initial interval of length `t`. -/
theorem count_le (P : ℕ → Prop) (t : ℕ) : count P t ≤ t := by
  unfold count
  exact (card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)

theorem count_mono (P : ℕ → Prop) : Monotone (count P) := by
  intro x y h
  exact card_le_card (filter_subset_filter _ (Icc_subset_Icc_right h))

theorem count_periodic {m : ℕ} {P : ℕ → Prop} (hP : ∀ v, P (v + m) ↔ P v) (R : ℕ) :
    count P R = R / m * count P m + count P (R % m) := by
  have sum_eq (t : ℕ) : count P t = ∑ v ∈ range t, if P (v+1) then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
    symm
    apply card_bij (fun v _ => v+1)
    · intro v hv
      obtain ⟨hi,hp⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, mem_range.mp hi⟩, hp⟩
    · exact fun _ _ _ _ h => Nat.succ.inj h
    · intro v hv
      obtain ⟨hi,hp⟩ := mem_filter.mp hv
      obtain ⟨hv1,hvt⟩ := mem_Icc.mp hi
      exact ⟨v-1, mem_filter.mpr ⟨mem_range.mpr (by omega),
        by rw [Nat.sub_add_cancel hv1]; exact hp⟩, Nat.sub_add_cancel hv1⟩
  have step (t : ℕ) : count P (m+t) = count P m + count P t := by
    rw [sum_eq, sum_eq, sum_eq, sum_range_add]
    congr 1
    refine sum_congr rfl fun v _ => ?_
    rw [show m+v+1 = v+1+m by omega, hP]
  have all (q : ℕ) : count P (m*q + R%m) = q * count P m + count P (R%m) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show m*(q+1) + R%m = m + (m*q + R%m) by ring, step, ih, Nat.succ_mul]
      omega
  simpa only [Nat.div_add_mod] using all (R/m)

/-- The largest allowed parameter for an affine numerator at most `M`. -/
def radius (e : ℕ) (M : ℤ) : ℕ := Nat.sqrt (M.toNat / e)

theorem le_radius {M : ℤ} {e v : ℕ} (he : 0 < e) (hv : 0 < v) :
    v ≤ radius e M ↔ (e:ℤ)*(v:ℤ)^2 ≤ M := by
  rw [radius, Nat.le_sqrt', Nat.le_div_iff_mul_le he, ← Nat.cast_le (α := ℤ),
    Nat.cast_mul, Nat.cast_pow, mul_comm]
  have hpos : 0 < (e:ℤ)*(v:ℤ)^2 := by positivity
  omega

/-- Quadratic congruence with a complete residue system represented by
`1,...,4*b`. The two allowed classes are `2*k.1 = 0,2`. -/
def congruence (a : ℤ) (b : ℕ) (k : ℕ × ℕ) (v : ℕ) : Prop :=
  4 * (b:ℤ) ∣ (k.2:ℤ)*(v:ℤ)^2 - (a + b*((2*k.1:ℕ):ℤ))

theorem congruence_periodic (a : ℤ) (b : ℕ) (k : ℕ × ℕ) (v : ℕ) :
    congruence a b k (v+4*b) ↔ congruence a b k v := by
  let z := a + b*((2*k.1:ℕ):ℤ)
  have hh : (k.2:ℤ) * ((v+4*b : ℕ) : ℤ)^2 - z = (k.2:ℤ) * (v : ℤ)^2 - z +
      4 * (b:ℤ) * ((k.2:ℤ) * (2 * (v : ℤ) + 4*b)) := by push_cast; ring
  unfold congruence
  rw [hh, dvd_add_left (dvd_mul_right _ _)]

theorem count_pattern (a : ℤ) (hb : 0 < b) (hj : k.1 ≤ 1) (he : 0 < k.2) (X : ℕ) :
    count (pattern a b k) X =
      ((Icc 1 (radius k.2 (a+b*(X:ℤ)))).filter (fun v : ℕ =>
        a + b ≤ (k.2:ℤ)*(v:ℤ)^2 ∧ congruence a b k v)).card := by
  let r := 2*k.1
  let A := (Icc 1 X).filter (pattern a b k)
  let V := (Icc 1 (radius k.2 (a+b*(X:ℤ)))).filter (fun v : ℕ =>
    a + b ≤ (k.2:ℤ)*(v:ℤ)^2 ∧ congruence a b k v)
  have hb' : 0 < (b:ℤ) := by positivity
  have hw : ∀ n ∈ A, ∃ v ∈ V, a + b*(n:ℤ) = (k.2:ℤ)*(v:ℤ)^2 := by
    intro n hn
    obtain ⟨hnI,hr,v,hv,h⟩ := mem_filter.mp hn
    obtain ⟨hn1, hnX⟩ := mem_Icc.mp hnI
    have hdiv : (n : ℤ) = (r : ℤ) + 4 * ((n/4 : ℕ) : ℤ) := by
      exact_mod_cast (show n = r + 4*(n/4) by unfold r; omega)
    refine ⟨v, mem_filter.mpr ⟨mem_Icc.mpr ⟨hv, ?_⟩, ?_, ?_⟩, h⟩
    · rw [le_radius he hv, ← h]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by omega) hb'.le)
    · rw [← h]
      exact add_le_add le_rfl (le_mul_of_one_le_right hb'.le (by omega))
    · refine ⟨((n/4 : ℕ) : ℤ), ?_⟩
      rw [← h, hdiv]
      unfold r
      ring
  choose f hf hfeq using hw
  refine card_bij f hf ?_ ?_
  · intro n hn m hm heq
    have hm' := hfeq m hm
    rw [← heq, ← hfeq n hn] at hm'
    have hh := mul_left_cancel₀ hb'.ne' (add_left_cancel hm')
    exact_mod_cast hh.symm
  · intro v hv
    obtain ⟨hvI, hv1, u, hu⟩ := mem_filter.mp hv
    obtain ⟨hv0, hvX⟩ := mem_Icc.mp hvI
    rw [le_radius he (show 0 < v from hv0)] at hvX
    let y := (r:ℤ) + 4*u
    have heq : a + b*y = (k.2:ℤ)*(v:ℤ)^2 := by
      unfold y r
      linear_combination -hu
    have hy1 : 1 ≤ y := by
      by_contra! hy
      have := mul_lt_mul_of_pos_left hy hb'
      rw [mul_one] at this
      omega
    have hyX : y ≤ (X : ℤ) := by
      by_contra! hy
      have := mul_lt_mul_of_pos_left hy hb'
      omega
    let n := y.toNat
    have hn : (n : ℤ) = y := Int.toNat_of_nonneg (by omega)
    have hnr : n % 4 = r := by unfold y r at hn; unfold r; omega
    rw [← hn] at heq
    have hmem : n ∈ A := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      hnr, v, hv0, heq⟩
    refine ⟨n, hmem, ?_⟩
    have hs := mul_left_cancel₀ (Nat.cast_ne_zero.mpr he.ne' : (k.2:ℤ) ≠ 0)
      ((hfeq n hmem).symm.trans heq)
    apply Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0)
    exact_mod_cast hs

/-- Exact count, including the lower cutoff and the final incomplete period. -/
theorem count_pattern_period (a : ℤ) (hb : 0 < b) (hj : k.1 ≤ 1) (he : 0 < k.2) (X : ℕ) :
    let c := count (congruence a b k)
    let R := radius k.2 (a+b*(X:ℤ))
    let L := radius k.2 (a+b-1)
    count (pattern a b k) X + c (min L R) =
      R / (4*b) * c (4*b) + c (R % (4*b)) := by
  intro c R L
  rw [count_pattern a hb hj he]
  let P := congruence a b k
  let A := (Icc 1 R).filter (fun v : ℕ => a + b ≤ (k.2:ℤ)*(v:ℤ)^2 ∧ P v)
  let B := (Icc 1 (min L R)).filter P
  have hu : (Icc 1 R).filter P = A ∪ B := by
    ext v
    simp only [A, B, mem_union, mem_filter, mem_Icc, le_min_iff]
    by_cases hv : 0 < v
    · have hL : v ≤ L ↔ (k.2:ℤ)*(v:ℤ)^2 ≤ a + b - 1 := le_radius he hv
      by_cases hpv : P v <;> simp only [hpv, and_true, and_false, or_self]
      omega
    · simp [show ¬1 ≤ v by omega]
  have hd' : Disjoint A B := by
    rw [disjoint_left]
    intro v hv hv'
    obtain ⟨hI, hv2, _⟩ := mem_filter.mp hv
    have hv0 : 0 < v := (mem_Icc.mp hI).1
    have hvL := (le_min_iff.mp (mem_Icc.mp (mem_filter.mp hv').1).2).1
    have hL : v ≤ L ↔ (k.2:ℤ)*(v:ℤ)^2 ≤ a + b - 1 := le_radius he hv0
    omega
  have hh := count_periodic (congruence_periodic a b k) R
  unfold count at hh
  rw [hu, card_union_of_disjoint hd'] at hh
  exact hh

end TaylorGalois.Binomial.CountField
