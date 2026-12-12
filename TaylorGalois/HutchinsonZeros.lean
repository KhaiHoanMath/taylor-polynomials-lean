import TaylorGalois.HutchinsonSeries

/-!
# The strict Hutchinson lemma

A single statement combining all the analytic conclusions of the paper's
Hutchinson lemma. The proof applies to every coefficient shift.
-/

noncomputable section

namespace TaylorGalois.Hutchinson

open Filter Real
open scoped Topology

/-- The strict Hutchinson criterion, including all normalized segments. -/
theorem hutchinson {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2) (r : ℕ) :
    let b := fun i => a (r+i)
    (∀ n, (segment a r n).natDegree = n ∧ (segment a r n).Splits ∧
      (segment a r n).Separable ∧ ∀ x ∈ (segment a r n).roots, x < 0) ∧
    (series b).radius = ⊤ ∧
    (∀ z : ℂ, AnalyticAt ℂ (entire b) z) ∧
    (∀ R : ℝ, 0 ≤ R → IsGreatest ((fun z : ℂ => ‖entire b z‖) '' Metric.sphere (0 : ℂ) R)
      (maximumModulus b R)) ∧
    Tendsto (fun R : ℝ => log (log (maximumModulus b R)) / log R) atTop (𝓝 0) ∧
    Set.Infinite {x : ℝ | x < 0 ∧ entire b (x : ℂ) = 0} ∧
    (∀ z : ℂ, entire b z = 0 → z.im = 0 ∧ z.re < 0 ∧ deriv (entire b) z ≠ 0) ∧
    ∀ k, ∃! z : ℂ, z.re ∈ gap b k ∧ entire b z = 0 := by
  intro b
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := shifted_entire_roots ha hc r
  refine ⟨segment_roots ha hc r, h₁, h₂, ?_, shifted_order_zero ha hc r, h₃, h₄, h₅⟩
  intro R hR
  refine isGreatest_maximumModulus (fun j => ha (r+j)) ?_ hR
  intro j
  simpa only [Nat.add_assoc] using hc (r+j)

/-!
## Effective approximation on closed disks

The following estimates apply to all coefficients satisfying the
additional smallness bound in Theorem A. The degree for a requested
dyadic precision is an explicit natural number.
-/

variable {a : ℕ → ℝ}

private def majorant (R : ℝ) (n : ℕ) : ℝ := ((2:ℝ)^(n^2))⁻¹ * R^n

private lemma majorant_step (R : ℝ) (m : ℕ) :
    majorant R (m+1) = majorant R m * (R / 2^(2*m+1)) := by
  unfold majorant
  rw [show (m+1)^2 = m^2 + (2*m+1) by ring, pow_add, pow_succ R, mul_inv, div_eq_mul_inv]
  ring

private lemma majorant_tail {R : ℝ} (hR : 0 ≤ R) {N : ℕ}
    (hb : R / 2^(2*N+3) ≤ 1/2) (j : ℕ) :
    majorant R (j+(N+1)) ≤ majorant R (N+1) * (1/2)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hl : R / 2^(2*(j+(N+1))+1) ≤ 1/2 := by
      refine le_trans ?_ hb
      exact div_le_div_of_nonneg_left hR (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega))
    rw [show j.succ + (N+1) = j+(N+1)+1 by omega, majorant_step R (j+(N+1)),
      pow_succ (1 / 2 : ℝ), ← mul_assoc]
    exact mul_le_mul ih hl (by positivity) (by unfold majorant; positivity)

/-- The geometric tail estimate from the effective construction. -/
theorem truncation_error (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2)
    (hsmall : ∀ j, 2 ≤ j → a j < ((2 : ℝ)^(j^2))⁻¹)
    {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hb : R / 2^(2*N+3) ≤ 1/2)
    {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖entire a z - truncation a N z‖ ≤ 2 * ((2:ℝ)^((N+1)^2))⁻¹ * R^(N+1) := by
  have hR := (norm_nonneg z).trans hz
  have ht := (hasSum_nat_add_iff' (N+1)).mpr (entire_hasSum ha hc z)
  have he : truncation a N z = ∑ i ∈ Finset.range (N+1), (a i : ℂ) * z^i := by
    simp [truncation, segment, Polynomial.map_sum, Polynomial.eval_finsetSum]
  rw [he, mul_assoc, mul_comm 2]
  apply ht.norm_le_of_bounded (hasSum_geometric_two.mul_left (majorant R (N+1)))
  intro j
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha _).le, norm_pow]
  apply le_trans _ (majorant_tail hR hb j)
  exact mul_le_mul (hsmall _ (by omega)).le (pow_le_pow_left₀ (norm_nonneg z) hz _)
    (by positivity) (by positivity)

/-- A disk of radius `R` and error at most `2⁻ᵏ` require only degree
`max 1 (max R k)`. Both inputs here are natural numbers. -/
theorem truncation_error_dyadic (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2)
    (hsmall : ∀ j, 2 ≤ j → a j < ((2 : ℝ)^(j^2))⁻¹)
    (R k : ℕ) {N : ℕ} (hN : max 1 (max R k) ≤ N)
    {z : ℂ} (hz : ‖z‖ ≤ (R : ℝ)) :
    ‖entire a z - truncation a N z‖ ≤ ((2:ℝ)^k)⁻¹ := by
  have hRN : (R : ℝ) ≤ (2:ℝ)^N := by
    exact_mod_cast (show R ≤ 2^N from (show R ≤ N by omega).trans N.lt_two_pow_self.le)
  have hb : (R : ℝ) / 2^(2*N+3) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    exact (mul_le_mul_of_nonneg_right hRN (by norm_num : (0:ℝ) ≤ 2)).trans
      (by rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega))
  refine (truncation_error ha hc hsmall (by omega : 1 ≤ N) hb hz).trans ?_
  calc
    _ ≤ 2 * ((2:ℝ)^((N+1)^2))⁻¹ * ((2:ℝ)^N)^(N+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRN _) (by positivity)
    _ = ((2:ℝ)^N)⁻¹ := by
      rw [← pow_mul, show (N+1)^2 = N*(N+1)+N+1 by ring, pow_succ, pow_add]
      field_simp
    _ ≤ _ := inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

end TaylorGalois.Hutchinson
