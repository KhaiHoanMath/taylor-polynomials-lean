import Mathlib.NumberTheory.Chebyshev
import TaylorGalois.PrimeZetaDeriv
import TaylorGalois.PrimeSupplyTransfer
import TaylorGalois.PrimeSupplyAnalytic
import TaylorGalois.TauberianNonvanishing

/-!
# The prime ideal theorem for prime norms

The coefficients of the negative logarithmic derivative are dominated
by the degree times the rational von Mangoldt function. Chebyshev's
estimates give the linear growth hypothesis of Wiener–Ikehara and show
that omitting prime powers of exponent at least two costs only `O(√x)`.
-/

namespace TaylorGalois
open Filter Finset NumberField Chebyshev
open scoped Topology

namespace PrimeZeta

variable {f : ℕ → ℝ} {d : ℝ}

private lemma chebyshev_upper (hd : 0 ≤ d)
    (hb : ∀ n, f n ≤ d * ArithmeticFunction.vonMangoldt n) (N : ℕ) :
    ∑ i ∈ range N, f i ≤ d * (Real.log 4 + 4) * N := by
  calc
    _ ≤ ∑ i ∈ range N, d * ArithmeticFunction.vonMangoldt i :=
      sum_le_sum fun i _ ↦ hb i
    _ ≤ d * psi N := by
      rw [psi_eq_sum_Icc, Nat.floor_natCast, ← mul_sum]
      refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ ?_) hd
      · exact fun i hi ↦ mem_Icc.mpr ⟨Nat.zero_le _, (mem_range.mp hi).le⟩
      · exact fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (psi_le_const_mul_self (Nat.cast_nonneg N)) hd

private lemma nonprime_weight (N : ℕ) :
    ∑ i ∈ Icc 0 N with ¬i.Prime, ArithmeticFunction.vonMangoldt i =
      psi N - theta N := by
  rw [psi_eq_sum_Icc, theta_eq_sum_Icc, Nat.floor_natCast,
    ← sum_filter_add_sum_filter_not (Icc 0 N) Nat.Prime ArithmeticFunction.vonMangoldt]
  have h : ∑ i ∈ Icc 0 N with i.Prime, ArithmeticFunction.vonMangoldt i =
      ∑ i ∈ Icc 0 N with i.Prime, Real.log i :=
    sum_congr rfl fun _ hi ↦ ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hi).2
  rw [h, add_sub_cancel_left]

private lemma negligible_nonprimes (hf : 0 ≤ f) (hd : 0 ≤ d)
    (hb : ∀ n, f n ≤ d * ArithmeticFunction.vonMangoldt n) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Icc 0 N with ¬n.Prime, f n) / N) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := psi_sub_theta_le_mul_sqrt
  have ht : Tendsto (fun N : ℕ ↦ d * (C * Real.sqrt N) / N) atTop (𝓝 0) := by
    simp_rw [← mul_assoc, mul_div_assoc (d * C), Real.sqrt_div_self, ← div_eq_mul_inv]
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun N ↦ div_nonneg (sum_nonneg fun i _ ↦ hf i) (Nat.cast_nonneg N)) (fun N ↦ ?_)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  refine (sum_le_sum fun i _ ↦ hb i).trans ?_
  rw [← mul_sum, nonprime_weight]
  exact mul_le_mul_of_nonneg_left (hC _) hd

/-- Wiener–Ikehara still gives the same main term when we retain only
prime arguments of a sequence dominated by a multiple of von Mangoldt. -/
theorem tendsto_sum_primes_div {C A : ℝ} {G : ℂ → ℂ}
    (h : IsWienerIkehara f C A G) (hd : 0 ≤ d)
    (hb : ∀ n, f n ≤ d * ArithmeticFunction.vonMangoldt n) :
    Tendsto (fun N : ℕ ↦ (∑ p ∈ Nat.primesLE N, f p) / N) atTop (𝓝 A) := by
  have ht := (WienerIkehara.tendsto_sum_div h).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := ht.sub (negligible_nonprimes h.nonneg hd hb)
  rw [sub_zero] at hh
  refine hh.congr fun N ↦ ?_
  simp only [Function.comp_apply, Nat.floor_natCast, Nat.primesLE_eq_filter_Icc_zero]
  rw [← sub_div, ← sum_filter_add_sum_filter_not (Icc 0 N) Nat.Prime f, add_sub_cancel_right]

end PrimeZeta

namespace Marks
open PrimeZeta

/-- Prime ideals of rational prime norm, counted with their logarithmic
weights, have main term `N` in every number field. -/
theorem weighted_prime_norm_limit (K : Type) [Field K] [NumberField K] :
    Tendsto (fun N : ℕ ↦ (∑ p ∈ Nat.primesLE N,
      (Nat.card (PrimesOfNorm K p) : ℝ) * Real.log p) / N) atTop (𝓝 1) := by
  obtain ⟨F, ha, he, h₁⟩ := regularized_extension K (quantitative K)
  have hne : F 1 ≠ 0 := h₁ ▸ Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K)
  obtain ⟨f, hf, hb, hp, hseries⟩ := logDeriv_coefficients K
  have hd : 0 ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  have h := isWienerIkehara_of_regularized hf (chebyshev_upper hd hb) ha he hne hseries
  refine (tendsto_sum_primes_div h hd hb).congr fun N ↦ ?_
  exact congrArg (· / (N : ℝ)) (sum_congr rfl fun p hmem ↦ hp p (Nat.mem_primesLE.mp hmem).2)

end Marks
end TaylorGalois
