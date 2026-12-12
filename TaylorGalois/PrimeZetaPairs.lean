import TaylorGalois.PrimeZetaLog
import TaylorGalois.PrimeSupplyZetaComplex
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Absolute convergence for prime powers and nonvanishing of the Dedekind zeta function

On the half-plane of absolute convergence, a prime-power term of exponent
`m+1` is bounded by the first term in absolute value times `2^(-m)`.
The first terms form a subseries of the differentiated ideal series.
Nonvanishing follows directly from the limit of the finite Euler products.
-/

open NumberField IsDedekindDomain Filter Topology
open scoped nonZeroDivisors

namespace TaylorGalois.PrimeZeta

variable (K : Type*) [Field K] [NumberField K]

theorem summable_pair {s : ℂ} (hs : 1 < s.re) :
    Summable (fun z : HeightOneSpectrum (𝓞 K) × ℕ =>
      (Real.log z.1.asIdeal.absNorm : ℂ) * ((z.1.asIdeal.absNorm : ℂ) ^ (-s)) ^ (z.2+1)) := by
  have h := (ideal_log_hasSum_complex K hs).summable.comp_injective
    (primeND_injective (R := 𝓞 K))
  simp only [Function.comp_def, primeND] at h
  have hg := summable_geometric_of_lt_one (r := (1:ℝ) / 2) (by norm_num) (by norm_num)
  refine Summable.of_norm_bounded (h.norm.mul_of_nonneg hg (fun _ => norm_nonneg _)
    (fun _ => by positivity)) ?_
  rintro ⟨v,m⟩
  have hb : ‖(v.asIdeal.absNorm : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
    rw [Complex.norm_natCast_cpow_of_re_ne_zero _ (by rw [Complex.neg_re]; linarith),
      Complex.neg_re]
    exact prime_rpow_le_half K hs v
  rw [pow_succ', ← mul_assoc, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb m) (norm_nonneg _)

theorem zeta_ne_zero {s : ℂ} (hs : 1 < s.re) : dedekindZeta K s ≠ 0 := by
  let w (I : (Ideal (𝓞 K))⁰) := (I.val.absNorm : ℂ) ^ (-s)
  have h1 : w 1 = 1 := by simp [w]
  have hm : ∀ I J, w (I * J) = w I * w J := by
    intro I J
    simp only [w, Submonoid.coe_mul, map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  have hw := ideal_hasSum_complex K hs
  have he := tendsto_sieve_product hw h1 hm hw.summable.norm
  intro hz
  simp only [hz, mul_zero] at he
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds he)

end TaylorGalois.PrimeZeta
