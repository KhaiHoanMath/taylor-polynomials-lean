import TaylorGalois.LargeGapEnergy

/-!
# The two-unit tail budget

For `c = 1 + N X^k` and `d = -(N+1)`, two nonzero tails would make
the two low coefficient vectors opposite reflections. Their product would
then force an integer square to equal `(N+1)(N+2)`, which is impossible.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.LargeGap
open Polynomial Finset

def front (N : ℤ) (k : ℕ) : ℤ[X] := 1 + C N * X^k
def back (N : ℤ) : ℤ[X] := C (-(N+1))
def budget (N : ℤ) : ℤ := 1 + N^2 + (N+1)^2

theorem front_back (N : ℤ) (k : ℕ) :
    front N k * back N = C (-(N+1)) + C (-(N*(N+1))) * X^k := by
  simp only [front, back, map_neg, map_mul]
  ring

theorem front_back_zero (N : ℤ) {k : ℕ} (hk : 0 < k) :
    (front N k * back N).coeff 0 = -(N+1) := by
  rw [front_back]
  simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X_pow,
    ite_true, if_neg hk.ne, mul_zero, add_zero]

theorem front_back_middle (N : ℤ) {k : ℕ} (hk : 0 < k) :
    (front N k * back N).coeff k = -(N*(N+1)) := by
  rw [front_back]
  simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X_pow,
    if_neg hk.ne', ite_true, mul_one, zero_add]

theorem front_back_degree (N : ℤ) (k : ℕ) :
    (front N k * back N).natDegree ≤ k := by
  rw [front_back]
  exact natDegree_add_le_of_degree_le (by rw [natDegree_C]; omega)
    (natDegree_C_mul_X_pow_le _ _)

theorem symmetric_low_ext {p q : ℤ[X]} {k : ℕ}
    (hp : p.natDegree ≤ 2*k) (hq : q.natDegree ≤ 2*k)
    (hrp : p.reflect (2*k) = p) (hrq : q.reflect (2*k) = q)
    (hc : ∀ i ≤ k, p.coeff i = q.coeff i) : p = q := by
  ext i
  by_cases hi : i ≤ k
  · exact hc i hi
  by_cases ht : i ≤ 2*k
  · have hip := congrArg (fun f : ℤ[X] => f.coeff i) hrp
    have hiq := congrArg (fun f : ℤ[X] => f.coeff i) hrq
    rw [coeff_reflect, revAt_le ht] at hip hiq
    exact hip.symm.trans ((hc (2*k-i) (by omega)).trans hiq)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega),
      coeff_eq_zero_of_natDegree_lt (show q.natDegree < i by omega)]

/-- A product of low parts with opposite reflected coefficients is impossible. -/
theorem low_reflection_impossible {a b : ℤ[X]} {N : ℤ} {k : ℕ}
    (hN : 0 < N) (hk : 0 < k)
    (hc : ∀ i ≤ k, (a*b).coeff i = (front N k * back N).coeff i)
    (hr : ∀ i ≤ k, a.coeff i + b.coeff (k-i) = 0) : False := by
  let p := low a k
  let q := low b k
  have hp : p.natDegree ≤ k := low_degree a k
  have hq : q.natDegree ≤ k := low_degree b k
  have he : q = -(p.reflect k) := by
    ext i
    by_cases hi : i ≤ k
    · have hh := hr (k-i) (Nat.sub_le _ _)
      rw [Nat.sub_sub_self hi] at hh
      simp only [q, p, coeff_low, if_pos hi, coeff_neg, coeff_reflect,
        revAt_le hi, if_pos (Nat.sub_le k i)]
      omega
    · have hit : k < i := by omega
      simp [p, q, hi, revAt_eq_self_of_lt hit]
  have hsym : (p*q).reflect (2*k) = p*q := by
    rw [show 2*k = k+k by omega, reflect_mul _ _ hp hq, he,
      reflect_neg, reflect_reflect]
    ring
  let T : ℤ[X] := C (-(N+1)) + C (-(N*(N+1)))*X^k + C (-(N+1))*X^(2*k)
  have hT : T.natDegree ≤ 2*k := by
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · rw [natDegree_C]; omega
      · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    · exact natDegree_C_mul_X_pow_le _ _
  have hsT : T.reflect (2*k) = T := by
    simp only [T, reflect_add, reflect_C, reflect_C_mul_X_pow,
      revAt_le (show k ≤ 2*k by omega), show 2*k-k = k by omega,
      revAt_le (le_refl (2*k)), Nat.sub_self, pow_zero, mul_one]
    ring
  have hprod : p*q = T := by
    apply symmetric_low_ext ((natDegree_mul_le).trans (Nat.add_le_add hp hq) |>.trans
      (by omega)) hT hsym hsT
    intro i hi
    rw [show (p*q).coeff i = (a*b).coeff i from low_mul_coeff hi, hc i hi,
      front_back]
    have hik : 2*k ≠ i := by omega
    simp only [T, coeff_add, coeff_C_mul, coeff_X_pow,
      if_neg hik.symm, mul_zero, add_zero]
  have hev := congrArg (fun f : ℤ[X] => f.eval 1) hprod
  have hre : (p.reflect k).eval 1 = p.eval 1 := by
    let : Invertible (1 : ℤ) := invertibleOne
    have h := eval₂_reflect_mul_pow (RingHom.id ℤ) (1 : ℤ) k p hp
    simpa using h
  rw [eval_mul, he, eval_neg, hre] at hev
  simp only [T, eval_add, eval_C, eval_mul, eval_pow, eval_X, one_pow, mul_one] at hev
  exact sq_ne_mul_succ (M := N+1) (z := p.eval 1) (by omega) (by nlinarith)

/-- At least one factor is entirely supported in the low coefficient range. -/
theorem one_factor_low {a b : ℤ[X]} {N : ℤ} {k : ℕ}
    (hN : 0 < N) (hk : 0 < k)
    (hc : ∀ i ≤ k, (a*b).coeff i = (front N k * back N).coeff i)
    (hw : weight a + weight b ≤ budget N) :
    a.natDegree ≤ k ∨ b.natDegree ≤ k := by
  by_contra! hdeg
  have hai : a.coeff a.natDegree ≠ 0 := by
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hdeg.1)
  have hbi : b.coeff b.natDegree ≠ 0 := by
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hdeg.2)
  have ha := low_add_coeff_sq_le (p := a) hdeg.1
  have hb := low_add_coeff_sq_le (p := b) hdeg.2
  have ha1 := one_le_sq_of_ne_zero hai
  have hb1 := one_le_sq_of_ne_zero hbi
  have hcross := hc k le_rfl
  rw [front_back_middle N hk] at hcross
  have he := completion_of_squares a b k
  rw [hcross] at he
  have hn : 0 ≤ ∑ i ∈ range (k+1), (a.coeff i+b.coeff (k-i))^2 :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  have hz : (∑ i ∈ range (k+1), (a.coeff i+b.coeff (k-i))^2) = 0 := by
    dsimp [budget] at hw
    nlinarith
  apply low_reflection_impossible hN hk hc
  intro i hi
  have hz' := (sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ range (k+1)) =>
    sq_nonneg (a.coeff i+b.coeff (k-i)))).mp hz i (mem_range.mpr (by omega))
  exact sq_eq_zero_iff.mp hz'

end TaylorGalois.LargeGap
