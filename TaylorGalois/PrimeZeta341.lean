import Mathlib.NumberTheory.LSeries.Basic

/-!
# The three-frequency positivity inequality for Dirichlet series

On the unit circle, `3 + 4 Re(v) + Re(v²) = 2 (1 + Re(v))²`.
Apply the identity termwise to a convergent Dirichlet series with
nonnegative coefficients at three equally spaced points.
-/

namespace TaylorGalois.PrimeZeta

private lemma unit_combination {a : ℝ} (ha : 0 ≤ a) {v : ℂ} (hv : ‖v‖ = 1) :
    0 ≤ 3 * a + 4 * ((a : ℂ) * v).re + ((a : ℂ) * (v * v)).re := by
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have h : v.im * v.im = 1 - v.re * v.re := by
    simpa [sq, hv] using (Complex.sq_norm_sub_sq_re v).symm
  rw [h]
  convert (show 0 ≤ 2 * a * (1 + v.re) ^ 2 by positivity) using 1
  ring

theorem three_four_one {D : ℂ → ℂ} {f : ℕ → ℝ} (hf : 0 ≤ f)
    (hD : ∀ s : ℂ, 1 < s.re → HasSum (LSeries.term (fun n ↦ (f n : ℂ)) s) (D s))
    {x : ℝ} (hx : 1 < x) {u : ℂ} (hu : u.re = 0) :
    0 ≤ 3 * (D x).re + 4 * (D (x + u)).re + (D (x + (u + u))).re := by
  have h₀ := Complex.hasSum_re (hD x hx)
  have h₁ := Complex.hasSum_re (hD (x + u) (by simp [hu,hx]))
  have h₂ := Complex.hasSum_re (hD (x + (u + u)) (by simp [hu,hx]))
  refine (((h₀.mul_left 3).add (h₁.mul_left 4)).add h₂).nonneg ?_
  intro n
  by_cases hn : n = 0
  · simp [hn]
  let a := f n * (n : ℝ) ^ (-x)
  let v := (n : ℂ) ^ (-u)
  have ha : 0 ≤ a := mul_nonneg (hf n) (Real.rpow_nonneg n.cast_nonneg _)
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      Complex.neg_re, hu, neg_zero, Real.rpow_zero]
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hterm (s : ℂ) :
      LSeries.term (fun k ↦ (f k : ℂ)) (x + s) n = (a : ℂ) * (n : ℂ) ^ (-s) := by
    rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, neg_add,
      Complex.cpow_add _ _ hne, ← mul_assoc]
    simp only [a, Complex.ofReal_mul, Complex.ofReal_cpow n.cast_nonneg,
      Complex.ofReal_neg, Complex.ofReal_natCast]
  have hbase := hterm 0
  simp only [add_zero, neg_zero, Complex.cpow_zero, mul_one] at hbase
  rw [hbase, Complex.ofReal_re, hterm u, hterm (u+u), neg_add, Complex.cpow_add _ _ hne]
  exact unit_combination ha hv

end TaylorGalois.PrimeZeta
