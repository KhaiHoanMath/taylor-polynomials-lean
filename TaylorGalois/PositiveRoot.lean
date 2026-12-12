import TaylorGalois.Reciprocal
import Mathlib.Algebra.Polynomial.Splits

/-!
# A root of positive valuation

If every root of a split polynomial has nonpositive valuation and none
is zero, the constant term minimizes the valuation on its support. This
property of the linear factors is preserved by multiplication, since the
constant term is a product with just one contribution.
-/

open Polynomial

namespace TaylorGalois.Reciprocal

variable {K : Type*} [Field K] (v : DiscreteOrder K)

private theorem bottom_zero_C {a : K} (ha : a ≠ 0) : v.Bottom (C a) 0 := by
  refine ⟨by simpa using ha, ?_⟩
  intro t ht
  by_cases he : t = 0
  · subst t; exact le_rfl
  · exact (ht (coeff_C_of_ne_zero he)).elim

private theorem bottom_zero_X_sub_C {x : K} (hx : x ≠ 0) (hv : v.val x ≤ 0) :
    v.Bottom (X - C x) 0 := by
  have hone : v.val 1 = 0 := by
    have h := v.mul (one_ne_zero : (1 : K) ≠ 0) one_ne_zero
    rw [one_mul] at h
    omega
  refine ⟨by simpa using hx, ?_⟩
  intro t ht
  by_cases h₀ : t = 0
  · subst t; exact le_rfl
  by_cases h₁ : t = 1
  · simpa [h₁, v.neg, hone] using hv
  · exact (ht (by rw [coeff_sub, coeff_X_of_ne_one h₁, coeff_C_of_ne_zero h₀, sub_self])).elim

private theorem bottom_zero_mul {g h : K[X]} (hg : v.Bottom g 0) (hh : v.Bottom h 0) :
    v.Bottom (g * h) 0 := by
  refine (v.bottom_mul hg hh ?_).1
  intro x y e _ _
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

private theorem bottom_zero_prod (m : Multiset K) (h : ∀ x ∈ m, x ≠ 0 ∧ v.val x ≤ 0) :
    v.Bottom (m.map (X - C ·)).prod 0 := by
  induction m using Multiset.induction_on with
  | empty => simpa using bottom_zero_C v (one_ne_zero : (1 : K) ≠ 0)
  | cons x m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    obtain ⟨hx, hv⟩ := h x (Multiset.mem_cons_self ..)
    exact bottom_zero_mul v (bottom_zero_X_sub_C v hx hv)
      (ih fun y hy => h y (Multiset.mem_cons_of_mem hy))

/-- A negative coefficient valuation forces a root of positive valuation
when the polynomial splits and the constant term has valuation zero. -/
theorem exists_positive_root {f : K[X]} (hs : f.Splits) (hc : f.coeff 0 ≠ 0)
    (hv : v.val (f.coeff 0) = 0) {j : ℕ} (hj : f.coeff j ≠ 0)
    (hjv : v.val (f.coeff j) < 0) : ∃ x : K, f.IsRoot x ∧ x ≠ 0 ∧ 0 < v.val x := by
  by_contra hn
  have hf : f ≠ 0 := fun he => hc (by simp [he])
  have hr : ∀ x ∈ f.roots, x ≠ 0 ∧ v.val x ≤ 0 := by
    intro x hx
    have hx' := (mem_roots hf).mp hx
    have hx₀ : x ≠ 0 := by
      rintro rfl
      exact hc ((coeff_zero_eq_eval_zero f).trans hx')
    exact ⟨hx₀, le_of_not_gt fun h => hn ⟨x, hx', hx₀, h⟩⟩
  have hb : v.Bottom f 0 := by
    rw [hs.eq_prod_roots]
    exact bottom_zero_mul v (bottom_zero_C v (leadingCoeff_ne_zero.mpr hf))
      (bottom_zero_prod v f.roots hr)
  exact hjv.not_ge (hv.symm.trans_le (hb.2 j hj))

end TaylorGalois.Reciprocal
