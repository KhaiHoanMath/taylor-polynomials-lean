import TaylorGalois.AutomaticCanonicalPeriod

/-!
# Exact projection certificates recover the canonical-period limit

The existing executable search may find a convenient period different
from `lcm(1,...,s)`. Its rational matrix is nevertheless exactly the limit
at the canonical period. Two convergent power subsequences at positive
integer periods agree on their common-multiple subsequence.
-/

open Filter Topology
open scoped Matrix

noncomputable section
namespace TaylorGalois.Automatic

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Positive periods of convergent matrix powers always give the same limit. -/
theorem PowerLimit.period_unique {P L G : Matrix σ σ ℝ} {a b : ℕ}
    (ha : 0<a) (hb : 0<b) (hL : PowerLimit (P^a) L) (hG : PowerLimit (P^b) G) :
    L=G := by
  ext i j
  have h₁ := (hL i j).comp (tendsto_id.const_mul_atTop' hb)
  have h₂ := (hG i j).comp (tendsto_id.const_mul_atTop' ha)
  apply tendsto_nhds_unique h₁
  apply h₂.congr'
  apply Eventually.of_forall
  intro n
  change ((P^b)^(a*n)) i j=((P^a)^(b*n)) i j
  rw [← pow_mul,← pow_mul]
  exact congrArg (fun k => (P^k) i j) (by ring)

/-- Every accepted exact projection certificate supplies the matrix in
the manuscript's canonical-period statement. -/
theorem ProjectionCertificate.canonical {P L : Matrix σ σ ℚ} {d : ℕ} {r : ℚ}
    (h : ProjectionCertificate P d L r) (hP : Stochastic (realMatrix P)) :
    PowerLimit (realMatrix (P^canonicalPeriod σ)) (realMatrix L) := by
  obtain ⟨G,hG⟩ := exists_rational_canonical_power_limit P hP
  have h₁ : PowerLimit ((realMatrix P)^canonicalPeriod σ) (realMatrix G) := by
    simpa only [map_pow] using hG
  have h₂ : PowerLimit ((realMatrix P)^d) (realMatrix L) := by
    intro i j
    simpa only [pow_mul,realMatrix_apply] using h.tendsto i j
  have he := PowerLimit.period_unique canonicalPeriod_pos h.1 h₁ h₂
  exact he ▸ hG

/-- Exact certificates for different positive periods cannot disagree
about the rational projection matrix. -/
theorem ProjectionCertificate.matrix_unique {P L G : Matrix σ σ ℚ}
    {d e : ℕ} {r t : ℚ} (hL : ProjectionCertificate P d L r)
    (hG : ProjectionCertificate P e G t) : L=G := by
  apply realMatrix_injective
  apply PowerLimit.period_unique (P := realMatrix P) hL.1 hG.1
  · intro i j
    simpa only [pow_mul,realMatrix_apply] using hL.tendsto i j
  · intro i j
    simpa only [pow_mul,realMatrix_apply] using hG.tendsto i j

end TaylorGalois.Automatic
