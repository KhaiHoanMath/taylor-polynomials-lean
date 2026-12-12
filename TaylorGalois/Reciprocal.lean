import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An elementary alternative to the two-edge argument for irreducibility

A single coefficient of valuation −1 away from the unit constant term, with all
other coefficients integral, forces the degrees in any nontrivial
factorization.  We prove this directly over a field with an integer-valued
order.  The key is to look at the first and last indices attaining the
minimum valuation. Both are additive under multiplication. In a product
with a unique minimum each factor therefore has a unique minimum, and
each nonconstant factor must spend at least one unit of valuation at
one of the two endpoints. This avoids Hensel lifting and any assumption
about the residue characteristic.
-/

open Polynomial Finset
namespace TaylorGalois.Reciprocal

variable {K : Type*} [Field K]

/-- Integer-valued additive valuation on the nonzero elements of a field.
No convention about the value at zero is required. -/
structure DiscreteOrder (K : Type*) [Field K] where
  val : K → ℤ
  mul : ∀ {a b : K}, a ≠ 0 → b ≠ 0 → val (a * b) = val a + val b
  neg : ∀ a : K, val (-a) = val a
  add : ∀ {a b : K}, a + b ≠ 0 → min (val a) (val b) ≤ val (a + b)

/-- A polynomial whose constant is a unit and whose unique negative value is −1.
An endpoint index is allowed, covering the ordinary Eisenstein case. -/
structure TwoEdge (v : DiscreteOrder K) (f : K[X]) (j : ℕ) : Prop where
  constant_ne : f.coeff 0 ≠ 0
  constant_val : v.val (f.coeff 0) = 0
  leading_nonpos : v.val f.leadingCoeff ≤ 0
  special_ne : f.coeff j ≠ 0
  special_val : v.val (f.coeff j) = -1
  integral : ∀ i : ℕ, i ≠ j → f.coeff i ≠ 0 → 0 ≤ v.val (f.coeff i)

namespace DiscreteOrder

variable (v : DiscreteOrder K)

theorem sum_lower {ι : Type*} {s : Finset ι} {u : ι → K} {m : ℤ}
    (h : ∀ i ∈ s, u i ≠ 0 → m ≤ v.val (u i)) (hne : ∑ i ∈ s, u i ≠ 0) :
    m ≤ v.val (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert a s ha ih =>
    rw [sum_insert ha] at hne ⊢
    have ih' := ih (fun i hi => h i (mem_insert_of_mem hi))
    by_cases h₁ : u a = 0
    · rw [h₁, zero_add] at hne ⊢
      exact ih' hne
    have h₂ := h a (mem_insert_self ..) h₁
    by_cases h₃ : ∑ i ∈ s, u i = 0
    · rwa [h₃, add_zero]
    exact le_trans (le_min h₂ (ih' h₃)) (v.add hne)

theorem sum_exact {ι : Type*} {s : Finset ι} {u : ι → K} {a : ι}
    (ha : a ∈ s) (ha' : u a ≠ 0)
    (h : ∀ i ∈ s, i ≠ a → u i ≠ 0 → v.val (u a) < v.val (u i)) :
    (∑ i ∈ s, u i) ≠ 0 ∧ v.val (∑ i ∈ s, u i) = v.val (u a) := by
  classical
  rw [← add_sum_erase _ u ha]
  let b := ∑ i ∈ s.erase a, u i
  change u a + b ≠ 0 ∧ v.val (u a + b) = v.val (u a)
  by_cases hb : b = 0
  · simpa [hb] using ha'
  have hb' : v.val (u a) + 1 ≤ v.val b :=
    v.sum_lower (fun i hi hi' => h i (mem_erase.mp hi).2 (mem_erase.mp hi).1 hi') hb
  have hn : u a + b ≠ 0 := by
    intro e
    have ee : b = -u a := eq_neg_of_add_eq_zero_left (add_comm b (u a) ▸ e)
    rw [ee, v.neg] at hb'
    omega
  refine ⟨hn, le_antisymm ?_ (le_trans (le_min le_rfl (by omega)) (v.add hn))⟩
  have hrev := v.add (a := u a + b) (b := -b) (by simpa using ha')
  rw [add_neg_cancel_right, v.neg] at hrev
  omega

/-- An index at which the minimum coefficient valuation is attained. -/
def Bottom (f : K[X]) (i : ℕ) : Prop :=
  f.coeff i ≠ 0 ∧ ∀ t, f.coeff t ≠ 0 → v.val (f.coeff i) ≤ v.val (f.coeff t)

private theorem extremes {f : K[X]} (hf : f ≠ 0) :
    ∃ i k, v.Bottom f i ∧ v.Bottom f k ∧
      ∀ t, v.Bottom f t → i ≤ t ∧ t ≤ k := by
  classical
  obtain ⟨r, hr, h⟩ := exists_min_image f.support
    (fun i => v.val (f.coeff i)) (support_nonempty.mpr hf)
  let s := f.support.filter (v.Bottom f)
  have hs : ∀ t, t ∈ s ↔ v.Bottom f t := by
    intro t
    rw [show s = _ from rfl, mem_filter, mem_support_iff]
    exact ⟨fun hx => hx.2, fun hx => ⟨hx.1, hx⟩⟩
  have hne : s.Nonempty := ⟨r, (hs r).mpr
    ⟨mem_support_iff.mp hr, fun t ht => h t (mem_support_iff.mpr ht)⟩⟩
  obtain ⟨i, hi, hmin⟩ := exists_min_image s id hne
  obtain ⟨k, hk, hmax⟩ := exists_max_image s id hne
  exact ⟨i, k, (hs i).mp hi, (hs k).mp hk, fun t ht =>
    ⟨hmin t ((hs t).mpr ht), hmax t ((hs t).mpr ht)⟩⟩

/-- A unique minimal contribution to the coefficient of the product rules out cancellation. -/
theorem bottom_mul {g h : K[X]} {i k : ℕ}
    (hi : v.Bottom g i) (hk : v.Bottom h k)
    (hu : ∀ x y, x + y = i + k → v.Bottom g x → v.Bottom h y → (x, y) = (i, k)) :
    v.Bottom (g*h) (i+k) ∧
    v.val ((g*h).coeff (i+k)) = v.val (g.coeff i) + v.val (h.coeff k) := by
  let u : ℕ × ℕ → K := fun a => g.coeff a.1 * h.coeff a.2
  have hv : ∀ x y, u (x,y) ≠ 0 →
      v.val (g.coeff i) + v.val (h.coeff k) ≤ v.val (u (x,y)) := by
    intro x y hn
    obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hn
    exact (add_le_add (hi.2 x hx) (hk.2 y hy)).trans_eq (v.mul hx hy).symm
  have ht := v.sum_exact (u := u) (s := antidiagonal (i+k)) (a := (i,k))
    (mem_antidiagonal.mpr rfl) (mul_ne_zero hi.1 hk.1) (by
      rintro ⟨x,y⟩ hxy hne hn
      obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hn
      change v.val (g.coeff i * h.coeff k) < v.val (g.coeff x * h.coeff y)
      rw [v.mul hi.1 hk.1, v.mul hx hy]
      have ha := hi.2 x hx
      have hb := hk.2 y hy
      by_contra! he
      dsimp only at he
      apply hne
      apply hu x y (mem_antidiagonal.mp hxy)
      · exact ⟨hx, fun t hgt => le_trans (by omega) (hi.2 t hgt)⟩
      · exact ⟨hy, fun t hht => le_trans (by omega) (hk.2 t hht)⟩)
  have heq : v.val ((g*h).coeff (i+k)) = v.val (g.coeff i) + v.val (h.coeff k) := by
    rw [coeff_mul]
    exact ht.2.trans (v.mul hi.1 hk.1)
  refine ⟨⟨by rw [coeff_mul]; exact ht.1, ?_⟩, heq⟩
  intro t hgt
  rw [coeff_mul] at hgt
  rw [heq, coeff_mul]
  exact v.sum_lower (fun a _ => hv a.1 a.2) hgt

end DiscreteOrder

namespace TwoEdge

variable {v w : DiscreteOrder K} {j k : ℕ} {f g h : K[X]}

theorem ne_zero (hf : TwoEdge v f j) : f ≠ 0 := by
  intro h
  exact hf.constant_ne (by simp [h])

theorem special_pos (hf : TwoEdge v f j) : 0 < j := by
  have hx := hf.special_val
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h, hf.constant_val] at hx
  contradiction

theorem special_le (hf : TwoEdge v f j) : j ≤ f.natDegree :=
  le_natDegree_of_ne_zero hf.special_ne

private theorem bottom_eq (hf : TwoEdge v f j) {i : ℕ}
    (hi : v.Bottom f i) : i = j := by
  by_contra h
  have h₁ := hi.2 j hf.special_ne
  rw [hf.special_val] at h₁
  have h₂ := hf.integral i h hi.1
  omega

/-- Both factors have a unique minimum, and the corresponding indices
and valuations add to those of the product. -/
theorem factor_minima (hf : TwoEdge v (g*h) j) :
    ∃ i k, i + k = j ∧ v.Bottom g i ∧ v.Bottom h k ∧
      (∀ t, v.Bottom g t → t = i) ∧ (∀ t, v.Bottom h t → t = k) ∧
      v.val (g.coeff i) + v.val (h.coeff k) = -1 := by
  obtain ⟨hg, hh⟩ := mul_ne_zero_iff.mp hf.ne_zero
  obtain ⟨i, i', hi, hi', ig⟩ := v.extremes hg
  obtain ⟨k, k', hk, hk', kh⟩ := v.extremes hh
  have h₁ := v.bottom_mul hi hk (by
    intro x y e hx hy
    have := (ig x hx).1
    have := (kh y hy).1
    exact Prod.ext (by dsimp; omega) (by dsimp; omega))
  have h₂ := v.bottom_mul hi' hk' (by
    intro x y e hx hy
    have := (ig x hx).2
    have := (kh y hy).2
    exact Prod.ext (by dsimp; omega) (by dsimp; omega))
  have hj := hf.bottom_eq h₁.1
  have hj' := hf.bottom_eq h₂.1
  have := (ig i hi).2
  have := (kh k hk).2
  refine ⟨i, k, hj, hi, hk, ?_, ?_, ?_⟩
  · intro t ht
    have := ig t ht
    omega
  · intro t ht
    have := kh t ht
    omega
  · rw [← h₁.2, hj, hf.special_val]

/-- A nontrivial factorization has the forced degree pair
`{j, natDegree f - j}`. -/
theorem factor_degrees (hf : TwoEdge v (g*h) j)
    (hg : 0 < g.natDegree) (hh : 0 < h.natDegree) :
    g.natDegree = j ∨ h.natDegree = j := by
  obtain ⟨i, k, hik, hi, hk, hgi, hhk, hval⟩ := hf.factor_minima
  have hc := hf.constant_ne
  have hcv := hf.constant_val
  have hlv := hf.leading_nonpos
  rw [show (g*h).coeff 0 = g.coeff 0 * h.coeff 0 by simp [coeff_mul]] at hc hcv
  obtain ⟨hgc, hhc⟩ := mul_ne_zero_iff.mp hc
  obtain ⟨hgn, hhn⟩ := mul_ne_zero_iff.mp hf.ne_zero
  have hgl := leadingCoeff_ne_zero.mpr hgn
  have hhl := leadingCoeff_ne_zero.mpr hhn
  rw [v.mul hgc hhc] at hcv
  rw [leadingCoeff_mul, v.mul hgl hhl] at hlv
  have g0 := hi.2 0 hgc
  have h0 := hk.2 0 hhc
  rw [← coeff_natDegree] at hgl hhl hlv
  rw [← coeff_natDegree (p := h)] at hlv
  have g1 := hi.2 _ hgl
  have h1 := hk.2 _ hhl
  have gleft : v.val (g.coeff 0) ≤ v.val (g.coeff i) → 0 = i :=
    fun e => hgi 0 ⟨hgc, fun t ht => le_trans e (hi.2 t ht)⟩
  have hleft : v.val (h.coeff 0) ≤ v.val (h.coeff k) → 0 = k :=
    fun e => hhk 0 ⟨hhc, fun t ht => le_trans e (hk.2 t ht)⟩
  have gright : v.val (g.coeff g.natDegree) ≤ v.val (g.coeff i) → g.natDegree = i :=
    fun e => hgi _ ⟨hgl, fun t ht => le_trans e (hi.2 t ht)⟩
  have hright : v.val (h.coeff h.natDegree) ≤ v.val (h.coeff k) → h.natDegree = k :=
    fun e => hhk _ ⟨hhl, fun t ht => le_trans e (hk.2 t ht)⟩
  omega

/-- Two incompatible indices prove irreducibility.
The two orders may be valuations at places of any field. -/
theorem irreducible (hf : TwoEdge v f j) (hf' : TwoEdge w f k)
    (hne : j ≠ k) (hsum : j + k ≠ f.natDegree) : Irreducible f := by
  refine ⟨?_, ?_⟩
  · intro hu
    have h₁ := (isUnit_iff_degree_eq_zero.mp hu)
    have h₂ := natDegree_pos_iff_degree_pos.mp (hf.special_pos.trans_le hf.special_le)
    exact (ne_of_gt h₂) h₁
  intro g h e
  subst f
  obtain ⟨hg, hh⟩ := mul_ne_zero_iff.mp hf.ne_zero
  by_cases hg' : g.natDegree = 0
  · exact Or.inl (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hg, hg']; simp))
  by_cases hh' : h.natDegree = 0
  · exact Or.inr (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hh, hh']; simp))
  have h₁ := hf.factor_degrees (Nat.pos_of_ne_zero hg') (Nat.pos_of_ne_zero hh')
  have h₂ := hf'.factor_degrees (Nat.pos_of_ne_zero hg') (Nat.pos_of_ne_zero hh')
  rw [natDegree_mul hg hh] at hsum
  omega

end TwoEdge
end TaylorGalois.Reciprocal
