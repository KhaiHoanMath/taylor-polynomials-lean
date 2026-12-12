import TaylorGalois.EdgeClassOrder

/-!
# Two-edge polynomials at their roots

Write `cᵢ` for the coefficients and `e` for the order of the rational prime.
At a positive-order root only terms 0 and j have least order. At a
negative-order root these terms have indices j and n. Applying the Euler
derivative, with the outer index subtracted, eliminates that outer term.
After division by `cⱼ x^j` the resulting residues are j and j−n.
-/

open Polynomial Finset

namespace TaylorGalois.Reciprocal.Edge

variable {K : Type*} [Field K]

/-- The two-edge condition after extension of the order to a splitting field. -/
structure Scaled (v : DiscreteOrder K) (f : K[X]) (j : ℕ) (e : ℤ) : Prop where
  pos : 0 < e
  left : 0 < j
  right : j < f.natDegree
  constant_ne : f.coeff 0 ≠ 0
  constant_val : v.val (f.coeff 0) = 0
  leading_val : v.val f.leadingCoeff = 0
  special_ne : f.coeff j ≠ 0
  special_val : v.val (f.coeff j) = -e
  integral : ∀ i ∈ f.support, i ≠ j → 0 ≤ v.val (f.coeff i)

/-- The Euler derivative at a root, divided by its exceptional monomial. -/
noncomputable def normalized (f : K[X]) (j : ℕ) (x : K) : K :=
  x * f.derivative.eval x / (f.coeff j * x^j)

variable {v : DiscreteOrder K} {f : K[X]} {j : ℕ} {e : ℤ} {x : K}

private theorem eval_support (hr : f.IsRoot x) :
    ∑ i ∈ f.support, f.coeff i * x^i = 0 := by
  rw [IsRoot, eval_eq_sum, Polynomial.sum_def] at hr
  exact hr

private theorem euler_identity (hr : f.IsRoot x) (b : ℕ) :
    x * f.derivative.eval x =
      ∑ i ∈ f.support, ((i:K)-b) * (f.coeff i * x^i) := by
  have h : x * f.derivative.eval x =
      ∑ i ∈ f.support, (i:K) * (f.coeff i * x^i) := by
    rw [derivative_eval, Polynomial.sum_def, Finset.mul_sum]
    apply sum_congr rfl
    rintro (_|i) _
    · simp
    · rw [Nat.succ_sub_one, pow_succ]
      ring
  simp_rw [sub_mul]
  rw [sum_sub_distrib, ← Finset.mul_sum, eval_support hr, mul_zero, sub_zero, h]

namespace Scaled

theorem ne_zero (h : Scaled v f j e) : f ≠ 0 := by
  intro hf
  exact h.constant_ne (by simp [hf])

theorem root_ne (h : Scaled v f j e) (hr : f.IsRoot x) : x ≠ 0 := by
  rintro rfl
  exact h.constant_ne (by rw [coeff_zero_eq_eval_zero]; exact hr)

theorem order_ne (h : Scaled v f j e) (hr : f.IsRoot x) : v.val x ≠ 0 := by
  have hx := h.root_ne hr
  intro hz
  let u := fun i : ℕ => f.coeff i * x^i
  refine (v.sum_exact (u := u) (mem_support_iff.mpr h.special_ne)
    (mul_ne_zero h.special_ne (pow_ne_zero _ hx)) ?_).1 (eval_support hr)
  intro i hi hij _
  unfold u
  rw [v.mul h.special_ne (pow_ne_zero _ hx), v.mul (mem_support_iff.mp hi) (pow_ne_zero _ hx),
    v.pow_eq hx, v.pow_eq hx, hz, mul_zero, mul_zero, add_zero, add_zero, h.special_val]
  exact (neg_neg_of_pos h.pos).trans_le (h.integral _ hi hij)

/-- The outer index b can be either endpoint. -/
private theorem endpoint (h : Scaled v f j e) (hr : f.IsRoot x) {b : ℕ}
    (hb : f.coeff b ≠ 0) (hvb : v.val (f.coeff b) = 0)
    (hs : ∀ i ∈ f.support, i ≠ b → (b:ℤ) * v.val x < (i:ℤ) * v.val x) :
    ((j:ℤ)-b) * v.val x = e ∧ v.Red (normalized f j x) (((j:ℤ)-b : ℤ) : K) := by
  have hx := h.root_ne hr
  let u := fun i : ℕ => f.coeff i * x^i
  have hu (i : ℕ) (hi : f.coeff i ≠ 0) : u i ≠ 0 := mul_ne_zero hi (pow_ne_zero _ hx)
  have hv (i : ℕ) (hi : f.coeff i ≠ 0) :
      v.val (u i) = v.val (f.coeff i) + (i:ℤ) * v.val x := by
    rw [show u i = _ from rfl, v.mul hi (pow_ne_zero i hx), v.pow_eq hx]
  have high (i : ℕ) (hi : i ∈ f.support) (hij : i ≠ j) (hib : i ≠ b) :
      v.val (u b) < v.val (u i) := by
    rw [hv b hb, hv i (mem_support_iff.mp hi), hvb, zero_add]
    exact (hs i hi hib).trans_le (le_add_of_nonneg_left (h.integral _ hi hij))
  have ht := v.tie (u := u) (mem_support_iff.mpr h.special_ne) (mem_support_iff.mpr hb)
    (hu j h.special_ne) (hu b hb) (eval_support hr) (fun i hi hij hib _ => high i hi hij hib)
  constructor
  · rw [hv j h.special_ne, hv b hb, h.special_val, hvb] at ht
    rw [sub_mul]
    omega
  · let d := fun i : ℕ => ((i:K)-b) * u i
    have he : v.Red ((∑ i ∈ f.support, d i) / u j) (d j / u j) := by
      refine v.reduce_sum (mem_support_iff.mpr h.special_ne) (hu j h.special_ne) ?_
      intro i hi hij hdi
      have hib : i ≠ b := by rintro rfl; exact hdi (by simp [d])
      have hne : (i:K)-b ≠ 0 := left_ne_zero_of_mul hdi
      have hn : 0 ≤ v.val ((i:K)-b) := by
        simpa only [Int.cast_sub, Int.cast_natCast] using v.int_integral ((i:ℤ)-b) (by
          simpa only [Int.cast_sub, Int.cast_natCast] using hne)
      rw [ht, show d i = ((i:K)-b) * u i from rfl, v.mul hne (hu i (mem_support_iff.mp hi))]
      exact (high i hi hij hib).trans_le (le_add_of_nonneg_left hn)
    rw [show d j = ((j:K)-b) * u j from rfl, mul_div_cancel_right₀ _ (hu j h.special_ne)] at he
    rw [normalized, euler_identity hr b, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact he

theorem positive (h : Scaled v f j e) (hr : f.IsRoot x) (hx : 0 < v.val x) :
    (j:ℤ) * v.val x = e ∧ v.Red (normalized f j x) ((j:ℤ) : K) := by
  have hh := h.endpoint hr h.constant_ne h.constant_val (by
    intro i _ hi
    exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.pos_of_ne_zero hi) hx)
  simpa only [Nat.cast_zero, sub_zero] using hh

theorem negative (h : Scaled v f j e) (hr : f.IsRoot x) (hx : ¬0 < v.val x) :
    ((f.natDegree-j:ℕ):ℤ) * v.val x = -e ∧
      v.Red (normalized f j x) ((-((f.natDegree-j:ℕ):ℤ) : ℤ) : K) := by
  have hl : f.coeff f.natDegree ≠ 0 := by
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr h.ne_zero
  have hv := lt_of_le_of_ne (not_lt.mp hx) (h.order_ne hr)
  have hh := h.endpoint hr hl (by rw [coeff_natDegree]; exact h.leading_val) (by
    intro i hi hi'
    have hs := lt_of_le_of_ne (le_natDegree_of_ne_zero (mem_support_iff.mp hi)) hi'
    exact mul_lt_mul_of_neg_right (by exact_mod_cast hs) hv)
  rw [Nat.cast_sub h.right.le, neg_sub]
  exact ⟨by rw [← hh.1, ← neg_mul, neg_sub], hh.2⟩

end Scaled
end TaylorGalois.Reciprocal.Edge
