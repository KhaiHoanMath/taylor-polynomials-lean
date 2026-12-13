import TaylorGalois.AutomaticEndpoint

/-!
# Strict contraction on coboundaries for transitive support

Equality in a stochastic average would make a coboundary a nonzero
constant on a closed finite set, contradicting a minimum or maximum of
its potential on that set.
-/

open Filter Topology Finset
open scoped Classical Matrix

noncomputable section
namespace TaylorGalois.Automatic

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def TransitiveSupport (M : Matrix σ σ ℝ) : Prop :=
  ∀ i j k, 0 < M i j → 0 < M j k → 0 < M i k

theorem Stochastic.mulVec_upper {M : Matrix σ σ ℝ} (hM : Stochastic M)
    {v : σ → ℝ} {a : ℝ} (hv : ∀ i, v i ≤ a) (i : σ) : (M *ᵥ v) i ≤ a := by
  calc
    _ ≤ ∑ j, M i j * a := sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hv j) (hM.1 i j)
    _ = a := by rw [← sum_mul, hM.2, one_mul]

theorem Stochastic.norm_mulVec_le {M : Matrix σ σ ℝ} (hM : Stochastic M)
    (v : σ → ℝ) : ‖M *ᵥ v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
  intro i
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨hM.mulVec_lower (fun j => (neg_le_neg (norm_le_pi_norm v j)).trans
    (neg_abs_le (v j))) i,
    hM.mulVec_upper (fun j => (le_abs_self (v j)).trans (norm_le_pi_norm v j)) i⟩

theorem coboundary_mulVec_lt_upper {M : Matrix σ σ ℝ} (hM : Stochastic M)
    (htr : TransitiveSupport M) {v h : σ → ℝ} (he : (1 - M) *ᵥ h = v)
    {C : ℝ} (hC : 0 < C) (hv : ∀ j, v j ≤ C) (i : σ) : (M *ᵥ v) i < C := by
  by_contra hn
  have hvalue : (M *ᵥ v) i = C := le_antisymm (hM.mulVec_upper hv i) (not_lt.mp hn)
  have hzero : ∑ j, M i j * (C - v j) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hM.2, one_mul]
    change C - (M *ᵥ v) i = 0
    rw [hvalue, sub_self]
  have hconst (j : σ) (hj : 0 < M i j) : v j = C := by
    have ht := (sum_eq_zero_iff_of_nonneg
      (fun k _ => mul_nonneg (hM.1 i k) (sub_nonneg.mpr (hv k)))).mp hzero j (mem_univ j)
    have hz := (mul_eq_zero.mp ht).resolve_left hj.ne'
    linarith
  let S : Finset σ := univ.filter fun j => 0 < M i j
  have hS : S.Nonempty := by
    have hp : 0 < ∑ j, M i j := by rw [hM.2]; norm_num
    obtain ⟨j, _, hj⟩ := (sum_pos_iff_of_nonneg fun j _ => hM.1 i j).mp hp
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  obtain ⟨j, hjS, hmin⟩ := S.exists_min_image h hS
  have hj : 0 < M i j := (mem_filter.mp hjS).2
  have hlow : h j ≤ (M *ᵥ h) j := by
    calc
      h j = ∑ k, M j k * h j := by rw [← sum_mul, hM.2, one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro k _
        by_cases hk : 0 < M j k
        · exact mul_le_mul_of_nonneg_left
            (hmin k (mem_filter.mpr ⟨mem_univ _, htr i j k hj hk⟩)) (hM.1 j k)
        · have hk0 : M j k = 0 := le_antisymm (not_lt.mp hk) (hM.1 j k)
          simp [hk0]
  have hjv := congrFun he j
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hjv
  change h j - (M *ᵥ h) j = v j at hjv
  rw [hconst j hj] at hjv
  linarith

/-- Strict sup-norm contraction on every nonzero coboundary. -/
theorem norm_mulVec_lt_on_coboundary {M : Matrix σ σ ℝ} (hM : Stochastic M)
    (htr : TransitiveSupport M) {v h : σ → ℝ} (he : (1 - M) *ᵥ h = v)
    (hv : v ≠ 0) : ‖M *ᵥ v‖ < ‖v‖ := by
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  apply (pi_norm_lt_iff hn).mpr
  intro i
  rw [Real.norm_eq_abs, abs_lt]
  have hupper : (M *ᵥ v) i < ‖v‖ := coboundary_mulVec_lt_upper hM htr he hn
    (fun j => (le_abs_self (v j)).trans (norm_le_pi_norm v j)) i
  have hneg : (1 - M) *ᵥ (-h) = -v := by rw [Matrix.mulVec_neg, he]
  have hlower := coboundary_mulVec_lt_upper hM htr hneg hn
    (fun j => (neg_le_abs (v j)).trans (norm_le_pi_norm v j)) i
  rw [Matrix.mulVec_neg] at hlower
  exact ⟨by simpa using neg_lt_neg hlower, hupper⟩

end TaylorGalois.Automatic
