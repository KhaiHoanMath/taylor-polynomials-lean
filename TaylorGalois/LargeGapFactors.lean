import TaylorGalois.LargeGapTruncation
import TaylorGalois.LargeGapNumerator

/-!
# Rigidity of the exact low product

Two nonconstant factors already spend too much coefficient energy at their
two endpoints. Once one factor is constant, the relation `N+1` between the
coefficients forces its companion scalar to be a unit.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.LargeGap
open Polynomial Finset

theorem weight_C (s : ℤ) : weight (C s) = s^2 := by
  rw [weight_eq_sum (support_C_subset s), sum_singleton, coeff_C_zero]

theorem weight_C_mul (s : ℤ) (p : ℤ[X]) : weight (C s*p) = s^2 * weight p := by
  have hs : (C s*p).support ⊆ p.support := by
    intro i hi
    apply mem_support_iff.mpr
    intro h
    exact (mem_support_iff.mp hi) (by rw [coeff_C_mul, h, mul_zero])
  rw [weight_eq_sum hs]
  change (∑ i ∈ p.support, (C s*p).coeff i ^ 2) = s^2 * ∑ i ∈ p.support, p.coeff i^2
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [coeff_C_mul, mul_pow]

theorem two_end_squares_le {p : ℤ[X]} (hp : 0 < p.natDegree) :
    p.coeff 0^2 + p.leadingCoeff^2 ≤ weight p := by
  have h := sum_sq_le_weight p {0, p.natDegree}
  have hne : 0 ∉ ({p.natDegree} : Finset ℕ) := by simp [hp.ne]
  rw [sum_insert hne, sum_singleton, coeff_natDegree] at h
  exact h

theorem one_factor_constant {a b : ℤ[X]} {N : ℤ} {k : ℕ}
    (hN : 0 < N) (hk : 0 < k)
    (hab : a*b = front N k * back N)
    (hw : weight a + weight b ≤ budget N) :
    a.natDegree = 0 ∨ b.natDegree = 0 := by
  by_contra! hdeg
  have ha := two_end_squares_le (p := a) (by omega)
  have hb := two_end_squares_le (p := b) (by omega)
  have h0 := congrArg (fun p : ℤ[X] => p.coeff 0) hab
  rw [mul_coeff_zero, front_back_zero N hk] at h0
  have hlead := congrArg Polynomial.leadingCoeff hab
  rw [leadingCoeff_mul, front_back] at hlead
  have hn : -(N*(N+1)) ≠ 0 := by nlinarith
  have hlead' : (C (-(N+1)) + C (-(N*(N+1)))*X^k : ℤ[X]).leadingCoeff =
      -(N*(N+1)) := by
    rw [leadingCoeff_add_of_degree_lt (degree_lt_degree (show (C (-(N+1)) : ℤ[X]).natDegree <
      (C (-(N*(N+1)))*X^k : ℤ[X]).natDegree by
        rw [natDegree_C, natDegree_C_mul_X_pow _ _ hn]
        exact hk)), leadingCoeff_C_mul_X_pow]
  rw [hlead'] at hlead
  have hs0 := sq_nonneg (a.coeff 0 + b.coeff 0)
  have hsl := sq_nonneg (a.leadingCoeff + b.leadingCoeff)
  dsimp [budget] at hw
  nlinarith

theorem scalar_unit_of_budget {s t N : ℤ} (hN : 0 < N)
    (hst : s*t = -(N+1))
    (hw : s^2*(1+N^2) + t^2 ≤ budget N) : s = 1 ∨ s = -1 := by
  by_contra hs
  have hs0 : s ≠ 0 := by intro h; rw [h, zero_mul] at hst; omega
  have hs2 : 2 ≤ |s| := by
    by_contra h
    have hh := abs_le.mp (show |s| ≤ 1 by omega)
    omega
  have ht0 := abs_nonneg t
  have hs0' := abs_nonneg s
  have hprod : |s| * |t| = N+1 := by
    simpa only [abs_mul, abs_neg, abs_of_pos (show 0 < N+1 by omega)]
      using congrArg abs hst
  have htN : |t| ≤ N := by nlinarith
  have htsq : t^2 ≤ N^2 := by
    have h := mul_self_le_mul_self ht0 htN
    simpa only [← sq, sq_abs] using h
  have hssq : 4 ≤ s^2 := by
    have h := mul_self_le_mul_self (show (0:ℤ) ≤ 2 by omega) hs2
    simpa only [← sq, sq_abs, show (2:ℤ)^2 = 4 by norm_num] using h
  have hpos : 0 < (s^2-1)*(1+N^2-t^2) := mul_pos (by omega) (by omega)
  have hsq : (s*t)^2 = (N+1)^2 := by rw [hst, neg_sq]
  dsimp [budget] at hw
  nlinarith

theorem constant_right_rigid {a b : ℤ[X]} {N : ℤ} {k : ℕ}
    (hN : 0 < N) (hk : 0 < k) (hb : b.natDegree = 0)
    (hab : a*b = front N k * back N)
    (hw : weight a + weight b ≤ budget N) :
    (a = front N k ∧ b = back N) ∨ (a = -front N k ∧ b = -back N) := by
  let s := a.coeff 0
  let t := b.coeff 0
  have hbC : b = C t := eq_C_of_natDegree_eq_zero hb
  have hst : s*t = -(N+1) := by
    simpa only [s, t, mul_coeff_zero, front_back_zero N hk]
      using congrArg (fun p : ℤ[X] => p.coeff 0) hab
  have ht : t ≠ 0 := by intro h; rw [h, mul_zero] at hst; omega
  have haC : a = C s * front N k := by
    apply mul_right_cancel₀ (show (C t : ℤ[X]) ≠ 0 from C_ne_zero.mpr ht)
    calc
      a*C t = front N k*back N := by rwa [← hbC]
      _ = (C s*front N k)*C t := by
        rw [back, ← hst, map_mul]
        ring
  have hsc : s^2*(1+N^2)+t^2 ≤ budget N := by
    simpa only [haC, hbC, weight_C_mul, weight_C, weight_front N hk] using hw
  rcases scalar_unit_of_budget hN hst hsc with hs | hs
  · have ht' : t = -(N+1) := by rw [hs, one_mul] at hst; exact hst
    left
    constructor
    · rw [haC, hs, C_1, one_mul]
    · rw [hbC, ht', back]
  · have ht' : t = N+1 := by rw [hs, neg_one_mul] at hst; omega
    right
    constructor
    · rw [haC, hs, map_neg, C_1, neg_one_mul]
    · rw [hbC, ht', back, map_neg, neg_neg]

/-- The canonical exact factorizations under the coefficient-energy bound. -/
theorem exact_product_rigid {a b : ℤ[X]} {N : ℤ} {k : ℕ}
    (hN : 0 < N) (hk : 0 < k)
    (hab : a*b = front N k * back N)
    (hw : weight a + weight b ≤ budget N) :
    (a = front N k ∧ b = back N) ∨
    (a = -front N k ∧ b = -back N) ∨
    (a = back N ∧ b = front N k) ∨
    (a = -back N ∧ b = -front N k) := by
  rcases one_factor_constant hN hk hab hw with ha | hb
  · have hab' : b*a = front N k * back N := by rwa [mul_comm]
    have hw' : weight b + weight a ≤ budget N := by rwa [add_comm]
    rcases constant_right_rigid hN hk ha hab' hw' with h | h
    · exact Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩))
  · rcases constant_right_rigid hN hk hb hab hw with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- The finite truncation criterion required by the reciprocal-product proof. -/
theorem truncation_rigid {a b : ℤ[X]} {N : ℤ} {k m : ℕ}
    (hN : 0 < N) (hk : 0 < k) (hm : 4*k < m)
    (ha : a.natDegree < m) (hb : b.natDegree < m)
    (hc : ∀ i < m, (a*b).coeff i = (front N k * back N).coeff i)
    (hw : weight a + weight b ≤ weight (front N k) + weight (back N)) :
    (a = front N k ∧ b = back N) ∨
    (a = -front N k ∧ b = -back N) ∨
    (a = back N ∧ b = front N k) ∨
    (a = -back N ∧ b = -front N k) := by
  rw [weight_front_add_back N hk] at hw
  exact exact_product_rigid hN hk (truncation_exact hN hk hm ha hb hc hw) hw

end TaylorGalois.LargeGap
