import TaylorGalois.AutomaticTransitiveLimit
import TaylorGalois.AutomaticSupportPower
import TaylorGalois.AutomaticPowerRational

/-!
# Universal periodic limits of finite stochastic matrices

Finite support repetition supplies a positive exponent whose support is
transitive.  Strict contraction on coboundaries then constructs its power
limit.  Rational transition matrices have rational limits and admit finite
exact projection certificates.
-/

open Filter Topology Finset
open scoped Classical Matrix

noncomputable section
namespace TaylorGalois.Automatic

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Existence for every finite stochastic matrix; periodicity and several
recurrent classes are both allowed. -/
theorem exists_periodic_power_limit {P : Matrix σ σ ℝ} (hP : Stochastic P) :
    ∃ d : ℕ, 0 < d ∧ ∃ L : Matrix σ σ ℝ, PowerLimit (P ^ d) L := by
  obtain ⟨d, hd, htr⟩ := exists_transitive_support_power hP
  obtain ⟨L, hL⟩ := exists_limit_of_transitive_support (hP.pow d) htr
  exact ⟨d, hd, L, hL⟩

theorem exists_rational_periodic_power_limit (P : Matrix σ σ ℚ)
    (hP : Stochastic (realMatrix P)) :
    ∃ d : ℕ, 0 < d ∧ ∃ L : Matrix σ σ ℚ,
      PowerLimit (realMatrix (P ^ d)) (realMatrix L) := by
  obtain ⟨d, hd, L, hL⟩ := exists_periodic_power_limit hP
  have hL' : PowerLimit (realMatrix (P ^ d)) L := by simpa only [map_pow] using hL
  obtain ⟨G, hG⟩ := hL'.rational
  exact ⟨d, hd, G, hG.symm ▸ hL'⟩

theorem realMatrix_injective : Function.Injective (realMatrix (σ := σ)) := by
  intro A B h
  ext i j
  apply Rat.cast_injective (α := ℝ)
  exact congrFun (congrFun h i) j

/-- Completeness of finite projection certificates for a convergent rational
matrix: some positive power passes with the fixed rational radius `1/2`. -/
theorem certificate_exists_of_powerLimit {P L : Matrix σ σ ℚ}
    (hL : PowerLimit (realMatrix P) (realMatrix L)) :
    ∃ d : ℕ, ProjectionCertificate P d L (1/2) := by
  have hrows (i : σ) : Tendsto (fun n => ∑ j,
      |((realMatrix P) ^ n) i j - realMatrix L i j|) atTop (𝓝 (0 : ℝ)) := by
    have ht := tendsto_finsetSum univ (fun j _ =>
      ((hL i j).sub (tendsto_const_nhds (x := realMatrix L i j))).abs)
    simpa only [sub_self, abs_zero, sum_const_zero] using ht
  have hall : ∀ᶠ n in atTop, ∀ i, (∑ j,
      |((realMatrix P) ^ n) i j - realMatrix L i j|) < (1/2 : ℝ) := by
    apply eventually_all.mpr
    intro i
    exact (hrows i).eventually (gt_mem_nhds (by norm_num))
  obtain ⟨d, hd, hbound⟩ := ((eventually_gt_atTop 0).and hall).exists
  refine ⟨d, hd, ?_, ?_, ?_, by norm_num, by norm_num, ?_⟩
  · apply realMatrix_injective
    simp only [map_mul, map_pow]
    exact pow_mul_eq_of_mul_eq hL.left_fixed d
  · apply realMatrix_injective
    simp only [map_mul, map_pow]
    exact mul_pow_eq_of_mul_eq hL.right_fixed d
  · apply realMatrix_injective
    simpa only [map_mul] using hL.idempotent
  · intro i
    have hb := (hbound i).le
    have he : (realMatrix P) ^ d = realMatrix (P ^ d) := by simp
    rw [he] at hb
    simp only [realMatrix_apply] at hb
    change (∑ j, |(P ^ d) i j - L i j| : ℚ) ≤ 1/2
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hb

/-- Every rational stochastic matrix admits an exactly checkable periodic
projection certificate. This is the termination theorem for certificate
search and does not assume a limiting matrix. -/
theorem exists_projection_certificate (P : Matrix σ σ ℚ)
    (hP : Stochastic (realMatrix P)) :
    ∃ c : ℕ × Matrix σ σ ℚ, ProjectionCertificate P c.1 c.2 (1/2) := by
  obtain ⟨d, hd, L, hL⟩ := exists_rational_periodic_power_limit P hP
  obtain ⟨e, he⟩ := certificate_exists_of_powerLimit hL
  refine ⟨(d*e, L), ?_⟩
  rcases he with ⟨he, hleft, hright, hLL, hr, hr', hbound⟩
  refine ⟨Nat.mul_pos hd he, ?_, ?_, hLL, hr, hr', ?_⟩
  · simpa only [pow_mul] using hleft
  · simpa only [pow_mul] using hright
  · simpa only [pow_mul] using hbound

end TaylorGalois.Automatic
