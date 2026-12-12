import TaylorGalois.PrimeZetaEuler
import TaylorGalois.PrimeSupplyZeta

/-!
# The Dirichlet series for prime ideals near one

The linear terms of the logarithm of the Euler product differ from its
full sum by a bounded error. The class number formula determines the
logarithmic singularity.
-/

open NumberField IsDedekindDomain Filter Topology
open scoped nonZeroDivisors

namespace TaylorGalois.PrimeZeta

variable (K : Type*) [Field K] [NumberField K]

theorem summable_primes {s : ℝ} (hs : 1 < s) :
    Summable (fun v : HeightOneSpectrum (𝓞 K) => (v.asIdeal.absNorm : ℝ) ^ (-s)) := by
  have h := (ideal_hasSum K hs).summable.comp_injective (primeND_injective (R := 𝓞 K))
  simpa only [Function.comp_def, primeND] using h

theorem norm_prime_ge_two (v : HeightOneSpectrum (𝓞 K)) :
    2 ≤ (v.asIdeal.absNorm : ℝ) := by
  have h0 : v.asIdeal.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
  have h1 : v.asIdeal.absNorm ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp v.isPrime.ne_top
  exact_mod_cast (show 2 ≤ v.asIdeal.absNorm by omega)

theorem prime_rpow_le_half {s : ℝ} (hs : 1 < s) (v : HeightOneSpectrum (𝓞 K)) :
    (v.asIdeal.absNorm : ℝ) ^ (-s) ≤ 1 / 2 := by
  have h2 := norm_prime_ge_two K v
  have h1 : (1 : ℝ) ≤ v.asIdeal.absNorm := by linarith
  refine (Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg hs.le)).trans ?_
  rw [Real.rpow_neg_one, one_div]
  exact (inv_le_inv₀ (by linarith) (by norm_num)).mpr h2

theorem log_ideal_hasSum {s : ℝ} (hs : 1 < s) :
    HasSum (fun v : HeightOneSpectrum (𝓞 K) =>
      -Real.log (1 - (v.asIdeal.absNorm : ℝ) ^ (-s))) (Real.log (dedekindZeta K s).re) := by
  let w := fun I : (Ideal (𝓞 K))⁰ => (I.val.absNorm : ℝ) ^ (-s)
  have hh : ∀ v, w (primeND v) < 1 := by
    intro v
    simpa only [w, primeND] using (prime_rpow_le_half K hs v).trans_lt
      (show (1:ℝ) / 2 < 1 by norm_num)
  have h1 : w 1 = 1 := by simp [w]
  have hm : ∀ I J, w (I * J) = w I * w J := by
    intro I J
    simp only [w, Submonoid.coe_mul, map_mul, Nat.cast_mul]
    exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hn : ∀ I, 0 ≤ w I := fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  simpa only [primeND] using log_euler (ideal_hasSum K hs) h1 hm hn hh

private lemma log_error {x : ℝ} (hx : x ≤ 1 / 2) :
    0 ≤ -Real.log (1 - x) - x ∧ -Real.log (1 - x) - x ≤ 2 * x ^ 2 := by
  have h0 : 0 < 1 - x := by linarith
  constructor
  · linarith [Real.log_le_sub_one_of_pos h0]
  have h : (1 - x)⁻¹ ≤ 1 + x + 2 * x ^ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ h0]
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx)]
  linarith [Real.one_sub_inv_le_log_of_pos h0]

/-- Uniform error bound for discarding the higher powers of prime ideals. -/
theorem log_prime_error {s : ℝ} (hs : 1 < s) :
    let err := Real.log (dedekindZeta K s).re -
      ∑' v : HeightOneSpectrum (𝓞 K), (v.asIdeal.absNorm : ℝ) ^ (-s)
    0 ≤ err ∧ err ≤ 2 * ∑' v : HeightOneSpectrum (𝓞 K), (v.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ)) := by
  have h := (log_ideal_hasSum K hs).sub (summable_primes K hs).hasSum
  have hb := ((summable_primes K (s := 2) (by norm_num)).hasSum.mul_left 2)
  constructor
  · exact h.nonneg fun v => (log_error (prime_rpow_le_half K hs v)).1
  · rw [← hb.tsum_eq, ← h.tsum_eq]
    refine h.summable.tsum_le_tsum (fun v => ?_) hb.summable
    refine (log_error (prime_rpow_le_half K hs v)).2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have h2 := norm_prime_ge_two K v
    rw [sq, ← Real.rpow_add (by linarith : 0 < (v.asIdeal.absNorm : ℝ))]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

theorem log_denom_tendsto :
    Tendsto (fun s : ℝ => Real.log (1 / (s - 1))) (𝓝[>] 1) atTop := by
  have h : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using ((tendsto_id.mono_left (show 𝓝[>] (1:ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)).sub
        (tendsto_const_nhds (x := (1 : ℝ))))
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
      exact sub_pos.mpr hs
  simpa [Function.comp_def, one_div] using
    Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h)

/-- The positive residue fixes the coefficient of the logarithmic singularity. -/
theorem log_zeta_limit :
    Tendsto (fun s : ℝ => Real.log (dedekindZeta K s).re / Real.log (1 / (s - 1)))
      (𝓝[>] 1) (𝓝 1) := by
  have h : Tendsto (fun s : ℝ => (s - 1) * (dedekindZeta K s).re)
      (𝓝[>] 1) (𝓝 (dedekindZeta_residue K)) := by
    simpa [Function.comp_def, Complex.mul_re] using
      Complex.continuous_re.continuousAt.tendsto.comp
        (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
  have hq := (h.log (dedekindZeta_residue_ne_zero K)).div_atTop log_denom_tendsto
  have ht := hq.add (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin, h.eventually (lt_mem_nhds (dedekindZeta_residue_pos K)),
    log_denom_tendsto.eventually_gt_atTop 0] with s (hs : 1 < s) hz hd
  have hne : (dedekindZeta K s).re ≠ 0 := (mul_ne_zero_iff.mp hz.ne').2
  rw [Real.log_mul (sub_pos.mpr hs).ne' hne]
  rw [one_div, Real.log_inv] at hd ⊢
  have hlog : Real.log (s - 1) ≠ 0 := neg_ne_zero.mp hd.ne'
  field_simp
  ring

/-- Prime ideals have logarithmic divergence with leading coefficient one. -/
theorem prime_ideal_limit :
    Tendsto (fun s : ℝ => (∑' v : HeightOneSpectrum (𝓞 K), (v.asIdeal.absNorm : ℝ) ^ (-s)) /
      Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 1) := by
  have hb := (log_zeta_limit K).sub (log_denom_tendsto.const_div_atTop
    (2 * ∑' v : HeightOneSpectrum (𝓞 K), (v.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ))))
  rw [sub_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb (log_zeta_limit K) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, log_denom_tendsto.eventually_gt_atTop 0]
      with s (hs : 1 < s) hd
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_comm.mp (log_prime_error K hs).2) hd.le
  · filter_upwards [self_mem_nhdsWithin, log_denom_tendsto.eventually_gt_atTop 0]
      with s (hs : 1 < s) hd
    exact div_le_div_of_nonneg_right (sub_nonneg.mp (log_prime_error K hs).1) hd.le

end TaylorGalois.PrimeZeta
