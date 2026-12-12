import TaylorGalois.NewtonOrder
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Roots realizing both slopes

For a split polynomial with one exceptional coefficient, a positive-order
root has a prescribed order, by comparison of terms in the root equation.
Reversal gives the negative-order root and its order.
-/

open Polynomial Finset NumberField IsDedekindDomain WithZero
open TaylorGalois.Reciprocal
namespace TaylorGalois.Inertia

variable {K : Type*} [Field K]

theorem positive_slope (v : DiscreteOrder K) {f : K[X]} (hs : f.Splits)
    {j e : ℕ} (he : 0 < e) (hc : f.coeff 0 ≠ 0) (hc' : v.val (f.coeff 0) = 0)
    (hj : f.coeff j ≠ 0) (hj' : v.val (f.coeff j) = -(e:ℤ))
    (hi : ∀ i, i ≠ j → f.coeff i ≠ 0 → 0 ≤ v.val (f.coeff i)) :
    ∃ x, f.IsRoot x ∧ x ≠ 0 ∧ 0 < v.val x ∧ j * (v.val x).natAbs = e := by
  obtain ⟨x, hr, hx, hv⟩ := exists_positive_root v hs hc hc' hj (by rw [hj']; omega)
  refine ⟨x, hr, hx, hv, ?_⟩
  let u := fun i : ℕ => f.coeff i * x^i
  let s := range (f.natDegree+1)
  have hz : ∑ i ∈ s, u i = 0 := (eval_eq_sum_range (p := f) x).symm.trans hr
  have h₀ : u 0 = f.coeff 0 := by simp [u]
  have hu₀ : v.val (u 0) = 0 := h₀ ▸ hc'
  have hpos (i : ℕ) (hi0 : i ≠ 0) (hij : i ≠ j) (hu : u i ≠ 0) :
      0 < v.val (u i) := by
    have hb : f.coeff i ≠ 0 := left_ne_zero_of_mul hu
    unfold u
    rw [v.mul hb (pow_ne_zero i hx), v.pow_eq hx]
    exact add_pos_of_nonneg_of_pos (hi i hij hb)
      (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hi0) hv)
  have ht : v.val (u j) = 0 := by
    rcases lt_trichotomy (v.val (u j)) 0 with h|h|h
    · exfalso
      refine (v.sum_exact (s := s) (u := u) (a := j)
        (mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero hj)))
        (mul_ne_zero hj (pow_ne_zero j hx)) ?_).1 hz
      intro i _ hij hui
      by_cases hi0 : i = 0
      · rwa [hi0, hu₀]
      exact h.trans (hpos i hi0 hij hui)
    · exact h
    · exfalso
      refine (v.sum_exact (s := s) (u := u) (a := 0)
        (mem_range.mpr (Nat.succ_pos _)) (by rw [h₀]; exact hc) ?_).1 hz
      intro i _ hi0 hui
      rw [hu₀]
      by_cases hij : i = j
      · rwa [hij]
      exact hpos i hi0 hij hui
  change v.val (f.coeff j * x^j) = 0 at ht
  rw [v.mul hj (pow_ne_zero j hx), hj', v.pow_eq hx] at ht
  have h : (j:ℤ) * v.val x = e := by omega
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs h

private theorem splits_reverse {f : K[X]} (hs : f.Splits) : f.reverse.Splits := by
  have h (m : Multiset K) : (m.map (X - C ·)).prod.reverse.Splits := by
    induction m using Multiset.induction_on with
    | empty =>
      apply Splits.of_natDegree_le_one
      exact reverse_natDegree_le _ |>.trans (by simp)
    | cons x m ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain]
      exact (Splits.of_natDegree_le_one
        ((reverse_natDegree_le _).trans (natDegree_X_sub_C x).le)).mul ih
  rw [hs.eq_prod_roots, reverse_mul_of_domain, reverse_C]
  exact (Splits.C _).mul (h f.roots)

/-- Applying the same argument to the reverse polynomial recovers
the second slope, with the opposite sign. -/
theorem negative_slope (V : Valuation K ℤᵐ⁰) {f : K[X]} (hs : f.Splits)
    {j e : ℕ} (he : 0 < e) (hc : f.leadingCoeff ≠ 0)
    (hc' : (orderOfValuation V).val f.leadingCoeff = 0)
    (hj : f.coeff j ≠ 0) (hj' : (orderOfValuation V).val (f.coeff j) = -(e:ℤ))
    (hi : ∀ i, i ≠ j → f.coeff i ≠ 0 → 0 ≤ (orderOfValuation V).val (f.coeff i)) :
    ∃ x, f.IsRoot x ∧ x ≠ 0 ∧ (orderOfValuation V).val x < 0 ∧
        (f.natDegree - j) * ((orderOfValuation V).val x).natAbs = e := by
  let v := orderOfValuation V
  let k := revAt f.natDegree j
  have hk : f.reverse.coeff k = f.coeff j := by rw [coeff_reverse, revAt_invol]
  have hr (i : ℕ) (hi' : i ≠ k) (hn : f.reverse.coeff i ≠ 0) :
      0 ≤ v.val (f.reverse.coeff i) := by
    rw [coeff_reverse] at hn ⊢
    refine hi _ ?_ hn
    intro hj
    exact hi' (by unfold k; rw [← hj, revAt_invol])
  obtain ⟨y, hy, hy', hv, hval⟩ := positive_slope v (splits_reverse hs) (j := k) he
    (by rwa [coeff_zero_reverse]) (by rwa [coeff_zero_reverse]) (by rwa [hk]) (by rwa [hk]) hr
  have hi' : v.val y⁻¹ = -v.val y := by
    change -(V y⁻¹).log = -(-(V y).log)
    rw [map_inv₀, log_inv]
  refine ⟨y⁻¹, ?_, inv_ne_zero hy', hi'.trans_lt (neg_neg_of_pos hv), ?_⟩
  · let : Invertible y⁻¹ := invertibleOfNonzero (inv_ne_zero hy')
    have h := eval₂_reverse_eq_zero_iff (RingHom.id K) y⁻¹ f
    rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id] at h
    exact h.mp hy
  · rw [hi', Int.natAbs_neg, ← revAt_le (le_natDegree_of_ne_zero hj)]
    exact hval

end TaylorGalois.Inertia
