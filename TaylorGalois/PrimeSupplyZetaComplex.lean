import TaylorGalois.PrimeSupplyZeta
import Mathlib.NumberTheory.LSeries.Deriv

/-!
# Complex ideal sums for the Dedekind zeta function and its derivative

Every norm fiber carries a constant weight. Consequently regrouping
by the norm preserves absolute convergence, even for complex weights.
-/

namespace TaylorGalois.PrimeZeta
open Filter Ideal Topology nonZeroDivisors NumberField LSeries

noncomputable section
variable (K : Type*) [Field K] [NumberField K]

theorem normCount_abscissa :
    abscissaOfAbsConv (fun n => (normCount K n : ℂ)) ≤ (1 : ℝ) := by
  apply abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
  intro x hx
  exact LSeriesSummable_of_sum_norm_bigO_and_nonneg (normCount_growth K)
    (fun _ => Nat.cast_nonneg _) zero_le_one hx

theorem normCount_abscissa_lt {s : ℂ} (hs : 1 < s.re) :
    abscissaOfAbsConv (fun n => (normCount K n : ℂ)) < s.re :=
  (normCount_abscissa K).trans_lt (by exact_mod_cast hs)

private theorem complex_fibers {f : ℕ → ℂ} (h0 : f 0 = 0) {z : ℂ}
    (h : HasSum (fun n => (normCount K n : ℂ) * f n) z) :
    HasSum (fun I : (Ideal (𝓞 K))⁰ => f (absNorm I.val)) z := by
  let F : Ideal (𝓞 K) → ℂ := fun I => f (absNorm I)
  have hsupp : Function.support F ⊆ ((Ideal (𝓞 K))⁰ : Set (Ideal (𝓞 K))) := by
    intro I hI
    rw [SetLike.mem_coe, mem_nonZeroDivisors_iff_ne_zero]
    intro he
    apply hI
    simp only [F, he, Submodule.zero_eq_bot, absNorm_bot, h0]
  apply (hasSum_subtype_iff_of_support_subset hsupp).mpr
  let e := Equiv.sigmaFiberEquiv (fun I : Ideal (𝓞 K) => absNorm I)
  have hfib (n : ℕ) : HasSum (fun I : {I : Ideal (𝓞 K) // absNorm I = n} =>
      (F ∘ e) ⟨n, I⟩) ((normCount K n : ℂ) * f n) := by
    let β := {I : Ideal (𝓞 K) // absNorm I = n}
    have : Finite β := (finite_setOfPred_absNorm_eq (S := 𝓞 K) n).to_subtype
    have hsm : Summable (fun _ : β => f n) := Summable.of_finite
    have hsum := hsm.hasSum
    rw [tsum_const, nsmul_eq_mul] at hsum
    rw [normCount, Complex.ofReal_natCast]
    refine hsum.congr_fun fun I => ?_
    change f (absNorm I.val) = _
    rw [I.property]
  refine e.hasSum_iff.mp (h.sigma_of_hasSum hfib (Summable.of_norm ?_))
  apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
  refine ⟨fun n => (hfib n).summable.norm, h.summable.norm.congr ?_⟩
  intro n
  have he (I : {I : Ideal (𝓞 K) // absNorm I = n}) : (F ∘ e) ⟨n, I⟩ = f n := by
    change f (absNorm I.val) = _
    rw [I.property]
  simp only [he, tsum_const, nsmul_eq_mul, normCount, Complex.ofReal_natCast, norm_mul,
    Complex.norm_natCast]

private theorem zeta_as_series :
    dedekindZeta K = LSeries (fun n => (normCount K n : ℂ)) := by
  funext s
  simp only [dedekindZeta, normCount, Complex.ofReal_natCast]

/-- The absolutely convergent complex ideal expansion. -/
theorem ideal_hasSum_complex {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : (Ideal (𝓞 K))⁰ => (absNorm I.val : ℂ) ^ (-s))
      (dedekindZeta K s) := by
  have hs₀ : s ≠ 0 := Complex.ne_zero_of_re_pos (zero_lt_one.trans hs)
  apply complex_fibers K (f := fun n => (n : ℂ) ^ (-s))
  · rw [Nat.cast_zero, Complex.zero_cpow (neg_ne_zero.mpr hs₀)]
  rw [zeta_as_series]
  have h := LSeriesSummable_of_abscissaOfAbsConv_lt_re (normCount_abscissa_lt K hs)
  refine (Summable.hasSum h).congr_fun fun n => ?_
  rw [term_of_ne_zero' hs₀, Complex.cpow_neg, div_eq_mul_inv]

/-- The logarithmically weighted sum equals the negative derivative. -/
theorem ideal_log_hasSum_complex {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : (Ideal (𝓞 K))⁰ =>
      (Real.log (absNorm I.val) : ℂ) * (absNorm I.val : ℂ) ^ (-s))
      (-(deriv (dedekindZeta K) s)) := by
  have hs₀ : s ≠ 0 := Complex.ne_zero_of_re_pos (zero_lt_one.trans hs)
  apply complex_fibers K (f := fun n => (Real.log n : ℂ) * (n : ℂ) ^ (-s))
  · simp
  have ha := normCount_abscissa_lt K hs
  rw [zeta_as_series, LSeries_deriv ha, neg_neg]
  have h := LSeriesSummable_logMul_of_lt_re ha
  refine (Summable.hasSum h).congr_fun fun n => ?_
  rw [term_of_ne_zero' hs₀, logMul, Complex.cpow_neg, div_eq_mul_inv,
    Complex.ofReal_log (Nat.cast_nonneg n), Complex.ofReal_natCast]
  ring

end
end TaylorGalois.PrimeZeta
