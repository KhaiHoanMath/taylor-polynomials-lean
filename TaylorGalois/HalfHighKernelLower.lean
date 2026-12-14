import TaylorGalois.HalfHighKernelProducts
import TaylorGalois.HalfHighKernelRate
import TaylorGalois.HalfHighKernelError

/-! # Lower prime-product bounds extracted from a kernel certificate -/

namespace TaylorGalois.Primes.HalfHigh
open Nat Finset Bias

theorem errorBits_rate (e : List (ℕ × ℕ)) (N : ℕ)
    (he : ∀ v ∈ e, 0 < v.1) :
    (errorBits e N:ℚ) ≤ (160/100:ℚ)*N*envelopeRate e := by
  induction e with
  | nil => simp [envelopeRate,errorBits]
  | cons v e ih =>
    have h₁ := nat_div_rat_upper N v.1 (he v (by simp))
    have h₂ := nat_div_rat_upper (160*(N/v.1)) 100 (by decide)
    have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0:ℚ) ≤ 160/100 by norm_num)
    have hfloor : (160*(N/v.1)/100:ℕ) ≤ (160/100:ℚ)*((N:ℚ)/v.1) := by
      push_cast at h₂
      nlinarith only [h₂,h₃]
    have hh := mul_le_mul_of_nonneg_left hfloor (Nat.cast_nonneg (α:=ℚ) v.2)
    have ht := ih (fun u hu => he u (by simp [hu]))
    calc
      _ = (v.2:ℚ)*(160*(N/v.1)/100:ℕ) + (errorBits e N:ℚ) := by
        simp only [errorBits,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul]
      _ ≤ (v.2:ℚ)*((160/100:ℚ)*((N:ℚ)/v.1)) + (160/100:ℚ)*N*envelopeRate e :=
        add_le_add hh ht
      _ = _ := by
        simp only [envelopeRate,List.map_cons,List.sum_cons]
        ring

theorem kernel_rate_bound (A : KernelData) (N : ℕ)
    (hc : ∀ v ∈ A.chebyshev, 0 < v.1) (he : ∀ v ∈ A.errors, 0 < v.1) :
    coefficientRate A*N ≤ (lowExponent A N:ℚ) - highExponent A N -
      errorBits A.errors N + 3*positive A.chebyshev := by
  have hL := lowerBits_rate A.chebyshev N hc
  have hU := upperBits_rate A.chebyshev N hc
  have hE := errorBits_rate A.errors N he
  unfold coefficientRate lowExponent highExponent
  nlinarith only [hL,hU,hE]

theorem exponent_gap {A : KernelData} {n k : ℕ}
    (hn : 1000000 ≤ n) (hD : 0 < A.denominator)
    (hW : kernelNorm A ≤ 100*A.denominator)
    (hc : ∀ v ∈ A.chebyshev, 0 < v.1) (he : ∀ v ∈ A.errors, 0 < v.1)
    (hr : (A.denominator:ℚ)*(k+1)/6000 ≤ coefficientRate A) :
    highExponent A (6*n) + A.denominator*(k*n/1000) + errorBits A.errors (6*n) +
      A.denominator*((6*n)/100000) < lowExponent A (6*n) := by
  have hrate := kernel_rate_bound A (6*n) hc he
  have hpos : positive A.chebyshev ≤ 100*A.denominator :=
    (positive_le_norm _).trans ((Nat.le_add_right _ _).trans hW)
  have h₁ := nat_div_rat_upper (k*n) 1000 (by decide)
  have h₂ := nat_div_rat_upper (6*n) 100000 (by decide)
  have hD' : (0:ℚ) < A.denominator := by exact_mod_cast hD
  have hn' : (1000000:ℚ) ≤ n := by exact_mod_cast hn
  have hp' : (positive A.chebyshev:ℚ) ≤ 100*A.denominator := by exact_mod_cast hpos
  have hmul := mul_le_mul_of_nonneg_right hr (show (0:ℚ) ≤ 6*n by positivity)
  have hm₁ := mul_le_mul_of_nonneg_left h₁ hD'.le
  have hm₂ := mul_le_mul_of_nonneg_left h₂ hD'.le
  have hdn := mul_le_mul_of_nonneg_left hn' hD'.le
  have hmargin : (300:ℚ)*A.denominator <
      (94/100000:ℚ)*A.denominator*n := by nlinarith only [hdn,hD']
  push_cast at hrate h₁ h₂ hm₁ hm₂
  exact_mod_cast (show (highExponent A (6*n):ℚ) + A.denominator*(k*n/1000:ℕ) +
      errorBits A.errors (6*n) + A.denominator*((6*n)/100000:ℕ) < lowExponent A (6*n) by
    nlinarith only [hrate,hp',hmul,hm₁,hm₂,hmargin])

theorem target_product_lower {A : KernelData} {N K : ℕ}
    (hd : A.modulus = 3 ∨ A.modulus = 4) (hA : ∀ t, A.GoodAt t)
    (hN : 2^80 ≤ N) (hW : kernelNorm A ≤ 100*A.denominator)
    (he : ∀ v ∈ A.errors, 0 < v.1)
    (hlarge : ∀ v ∈ A.errors, 2^60 ≤ N/v.1)
    (hgap : highExponent A N + A.denominator*K + errorBits A.errors N +
      A.denominator*(N/100000) < lowExponent A N) (s : Bool) :
    2^K < targetProduct A s N := by
  by_contra! hsmall
  let R := kernelRatio A s N
  have hB := kernelRatio_budget A hd s N
  have hC := kernelRatio_cover hd hA (show 16 ≤ N by omega) s he
  have hP := Nat.pow_le_pow_left hsmall A.denominator
  have hE := errorProduct_le A.errors N hlarge
  have hS := kernel_error_bound hN hW
  have hCE : R.a ≤ R.b*(2^K)^A.denominator*2^(errorBits A.errors N)*
      (Bias.small N)^kernelNorm A := by
    exact hC.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul_left R.b hP) hE))
  have hpow : 2^(lowExponent A N)*R.b ≤
      2^(highExponent A N+A.denominator*K+errorBits A.errors N+
        A.denominator*(N/100000))*R.b := by
    calc
      _ ≤ 2^(highExponent A N)*R.a*(N+1)^(10*kernelNorm A) := hB
      _ ≤ 2^(highExponent A N)*(R.b*(2^K)^A.denominator*
          2^(errorBits A.errors N)*(Bias.small N)^kernelNorm A)*(N+1)^(10*kernelNorm A) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hCE)
      _ = R.b*2^(highExponent A N+A.denominator*K+errorBits A.errors N)*
          ((Bias.small N)^kernelNorm A*(N+1)^(10*kernelNorm A)) := by
        simp only [pow_add,Nat.mul_comm A.denominator K,pow_mul]
        ring
      _ ≤ R.b*2^(highExponent A N+A.denominator*K+errorBits A.errors N)*
          2^(A.denominator*(N/100000)) := Nat.mul_le_mul_left _ hS
      _ = _ := by rw [pow_add]; ring
  have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_right hpow R.hb)
  omega

end TaylorGalois.Primes.HalfHigh
