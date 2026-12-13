import TaylorGalois.AutomaticMatrixLimit

/-!
# Exact rational certificates for automatic-sequence limits

The verifier checks only finite rational matrix identities and inequalities.
Its soundness theorem supplies a rational limiting matrix and a geometric
error bound on the entire certified power subsequence.
-/

open Filter Topology Finset
open scoped Classical Matrix

namespace TaylorGalois.Automatic

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- All checks needed for a periodic power-limit certificate. -/
def ProjectionCertificate (P : Matrix σ σ ℚ) (d : ℕ) (L : Matrix σ σ ℚ) (r : ℚ) : Prop :=
  0 < d ∧ P ^ d * L = L ∧ L * P ^ d = L ∧ L * L = L ∧
    0 ≤ r ∧ r < 1 ∧ ∀ i, ∑ j, |(P ^ d - L) i j| ≤ r

instance (P : Matrix σ σ ℚ) (d : ℕ) (L : Matrix σ σ ℚ) (r : ℚ) :
    Decidable (ProjectionCertificate P d L r) := by
  unfold ProjectionCertificate
  infer_instance

/-- Executable, exact-arithmetic verification; no approximate eigenvalues
or floating-point comparisons occur. -/
def checkProjection (P : Matrix σ σ ℚ) (d : ℕ) (L : Matrix σ σ ℚ) (r : ℚ) : Bool :=
  decide (ProjectionCertificate P d L r)

theorem checkProjection_spec (P : Matrix σ σ ℚ) (d : ℕ) (L : Matrix σ σ ℚ) (r : ℚ) :
    checkProjection P d L r = true ↔ ProjectionCertificate P d L r := by
  simp [checkProjection]

noncomputable section

/-- Entrywise embedding of rational matrices into real matrices. -/
def realMatrix : Matrix σ σ ℚ →+* Matrix σ σ ℝ := (Rat.castHom ℝ).mapMatrix

@[simp] theorem realMatrix_apply (M : Matrix σ σ ℚ) (i j : σ) :
    realMatrix M i j = (M i j : ℝ) := rfl

theorem ProjectionCertificate.real_data {P L : Matrix σ σ ℚ} {d : ℕ} {r : ℚ}
    (h : ProjectionCertificate P d L r) :
    (realMatrix P) ^ d * realMatrix L = realMatrix L ∧
    realMatrix L * (realMatrix P) ^ d = realMatrix L ∧
    realMatrix L * realMatrix L = realMatrix L ∧
    (0 : ℝ) ≤ r ∧ (r : ℝ) < 1 ∧
    ∀ i, ∑ j, |((realMatrix P) ^ d - realMatrix L) i j| ≤ (r : ℝ) := by
  rcases h with ⟨_, hQL, hLQ, hLL, hr, hr', hR⟩
  refine ⟨?_, ?_, ?_, by exact_mod_cast hr, by exact_mod_cast hr', ?_⟩
  · simpa only [map_mul, map_pow] using congrArg realMatrix hQL
  · simpa only [map_mul, map_pow] using congrArg realMatrix hLQ
  · simpa only [map_mul] using congrArg realMatrix hLL
  · intro i
    have hm : (realMatrix P) ^ d - realMatrix L = realMatrix (P ^ d - L) := by
      simp
    rw [hm]
    simp only [realMatrix_apply]
    exact_mod_cast hR i

/-- The exact rational certificate yields the uniform entrywise error. -/
theorem ProjectionCertificate.error_le {P L : Matrix σ σ ℚ} {d : ℕ} {r : ℚ}
    (h : ProjectionCertificate P d L r) {n : ℕ} (hn : 0 < n) (i j : σ) :
    |((realMatrix P) ^ (d*n)) i j - (L i j : ℝ)| ≤ (r : ℝ) ^ n := by
  obtain ⟨hQL, hLQ, hLL, hr, _, hR⟩ := h.real_data
  simpa only [pow_mul, realMatrix_apply] using
    projection_error_le hQL hLQ hLL hr hR hn i j

/-- Soundness includes convergence and rationality of every limit entry. -/
theorem ProjectionCertificate.tendsto {P L : Matrix σ σ ℚ} {d : ℕ} {r : ℚ}
    (h : ProjectionCertificate P d L r) (i j : σ) :
    Tendsto (fun n => ((realMatrix P) ^ (d*n)) i j) atTop (𝓝 (L i j : ℝ)) := by
  obtain ⟨hQL, hLQ, hLL, hr, hr', hR⟩ := h.real_data
  simpa only [pow_mul, realMatrix_apply] using
    tendsto_pow_of_projection hQL hLQ hLL hr hr' hR i j

end
end TaylorGalois.Automatic
