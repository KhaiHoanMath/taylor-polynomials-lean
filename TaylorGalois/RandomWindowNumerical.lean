import TaylorGalois.RandomDyadicWindows

/-!
# Numerical decay for individual common-degree windows

The finite sieve's actual error expression has a uniform power saving in each
window whenever the cutoff and shift satisfy the displayed power bounds and
the discrepancy is at most n^(-40). The integer dyadic logarithm is also
bounded by every positive power, for the subsequent summation theorem.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace TaylorGalois.RandomPolynomial
open Finset Filter
open scoped Classical BigOperators Topology

/-- The exact error expression supplied by the four-prime window sieve. -/
def commonDegreeWindowExpression (C : ℝ) (K σ ℓ : ℕ) (Δ : ℝ) : ℝ :=
  4*(C*(ℓ:ℝ)^(-3/5:ℝ)+(400/199:ℝ)*(ℓ:ℝ)^(-1/40000:ℝ)+3*Δ)+
    (K:ℝ)*(σ:ℝ)^4*(8192*(ℓ:ℝ)^(-28/25:ℝ)+
      (6912*Real.exp 26)*(ℓ:ℝ)^31*Δ)

/-- A fixed coefficient for all the numerical error terms. -/
def windowSummationConstant (C : ℝ) : ℝ :=
  4*(C+(400/199:ℝ)+3)+8192+6912*Real.exp 26

theorem windowSummationConstant_nonneg {C : ℝ} (hC : 0≤C) :
    0≤windowSummationConstant C := by unfold windowSummationConstant; positivity

/-- A direct numerical bound for a single window, before any summation. -/
theorem commonDegreeWindowExpression_le {C : ℝ} (hC : 0≤C)
    {n K σ ℓ : ℕ} (hn : 1≤n)
    (hK : (n:ℝ)^(1/10:ℝ)≤K) (hKn : K≤n) (hℓn : ℓ≤n)
    (hℓ : (n:ℝ)^(9/100:ℝ)≤ℓ)
    (hrel : (K:ℝ)^(47/50:ℝ)≤ℓ)
    (hσ : (σ:ℝ)≤(n:ℝ)^(1/1000:ℝ))
    {Δ : ℝ} (hΔ0 : 0≤Δ) (hΔ : Δ≤(n:ℝ)^(-40:ℝ)) :
    commonDegreeWindowExpression C K σ ℓ Δ ≤
      windowSummationConstant C*(n:ℝ)^(-1/500000:ℝ) := by
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := zero_lt_one.trans_le hn1
  have hK0 : (0:ℝ)<K := (Real.rpow_pos_of_pos hn0 _).trans_le hK
  let T := (n:ℝ)^(-1/500000:ℝ)
  have hdegree : (ℓ:ℝ)^(-3/5:ℝ)≤T := by
    calc
      _ ≤ ((n:ℝ)^(9/100:ℝ))^(-3/5:ℝ) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn0 _) hℓ (by norm_num)
      _ = (n:ℝ)^(-27/500:ℝ) := by rw [←Real.rpow_mul hn0.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hdivisor : (ℓ:ℝ)^(-1/40000:ℝ)≤T := by
    calc
      _ ≤ ((n:ℝ)^(9/100:ℝ))^(-1/40000:ℝ) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn0 _) hℓ (by norm_num)
      _ = (n:ℝ)^(-9/4000000:ℝ) := by rw [←Real.rpow_mul hn0.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hdelta : Δ≤T := hΔ.trans
    (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  have hrough : (K:ℝ)*(σ:ℝ)^4*(ℓ:ℝ)^(-28/25:ℝ)≤T := by
    have hr : (K:ℝ)*(ℓ:ℝ)^(-28/25:ℝ)≤(K:ℝ)^(-33/625:ℝ) := by
      calc
        _ ≤ (K:ℝ)*((K:ℝ)^(47/50:ℝ))^(-28/25:ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hK0 _) hrel (by norm_num)) hK0.le
        _ = _ := by
          rw [←Real.rpow_mul hK0.le]
          conv_lhs => lhs; rw [←Real.rpow_one (K:ℝ)]
          rw [←Real.rpow_add hK0]
          norm_num
    calc
      _ = (σ:ℝ)^4*((K:ℝ)*(ℓ:ℝ)^(-28/25:ℝ)) := by ring
      _ ≤ ((n:ℝ)^(1/1000:ℝ))^4*(K:ℝ)^(-33/625:ℝ) :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg σ) hσ 4) hr
          (mul_nonneg hK0.le (by positivity)) (by positivity)
      _ ≤ ((n:ℝ)^(1/1000:ℝ))^4*((n:ℝ)^(1/10:ℝ))^(-33/625:ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn0 _) hK (by norm_num))
          (by positivity)
      _ = (n:ℝ)^(-4/3125:ℝ) := by
        rw [←Real.rpow_natCast,←Real.rpow_mul hn0.le,←Real.rpow_mul hn0.le,
          ←Real.rpow_add hn0]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hσn : (σ:ℝ)≤n := hσ.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1/1000:ℝ)≤1))
  have hcoefficient : (K:ℝ)*(σ:ℝ)^4*(ℓ:ℝ)^31≤(n:ℝ)^36 := by
    calc
      _ ≤ (n:ℝ)*(n:ℝ)^4*(n:ℝ)^31 :=
        mul_le_mul (mul_le_mul (by exact_mod_cast hKn)
          (pow_le_pow_left₀ (Nat.cast_nonneg σ) hσn 4) (by positivity) hn0.le)
          (pow_le_pow_left₀ (Nat.cast_nonneg ℓ) (by exact_mod_cast hℓn) 31)
          (by positivity) (by positivity)
      _ = _ := by ring
  have hweighted : (K:ℝ)*(σ:ℝ)^4*(ℓ:ℝ)^31*Δ≤T := by
    calc
      _ ≤ (n:ℝ)^36*(n:ℝ)^(-40:ℝ) :=
        mul_le_mul hcoefficient hΔ hΔ0 (by positivity)
      _ = (n:ℝ)^(-4:ℝ) := by rw [←Real.rpow_natCast,←Real.rpow_add hn0]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  calc
    _ = 4*(C*(ℓ:ℝ)^(-3/5:ℝ)+(400/199:ℝ)*(ℓ:ℝ)^(-1/40000:ℝ)+3*Δ)+
        8192*((K:ℝ)*(σ:ℝ)^4*(ℓ:ℝ)^(-28/25:ℝ))+
        (6912*Real.exp 26)*((K:ℝ)*(σ:ℝ)^4*(ℓ:ℝ)^31*Δ) := by
      unfold commonDegreeWindowExpression
      ring
    _ ≤ 4*(C*T+(400/199:ℝ)*T+3*T)+8192*T+(6912*Real.exp 26)*T := by
      apply add_le_add
      · apply add_le_add
        · apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hdegree hC)
            (mul_le_mul_of_nonneg_left hdivisor (by norm_num)))
            (mul_le_mul_of_nonneg_left hdelta (by norm_num))
        · exact mul_le_mul_of_nonneg_left hrough (by norm_num)
      · exact mul_le_mul_of_nonneg_left hweighted (by positivity)
    _ = _ := by unfold windowSummationConstant; dsimp [T]; ring

/-- The integer dyadic logarithm grows slower than every positive power. -/
theorem eventually_natLog_windows_le_rpow {a : ℝ} (ha : 0<a) :
    ∀ᶠ n : ℕ in atTop, ((Nat.log 2 n+1:ℕ):ℝ)≤(n:ℝ)^a := by
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_const_log_le_rpow (1/Real.log 2+1) ha,
    eventually_ge_atTop 1] with n hsmall hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<n := by omega
  have hpower : (2:ℝ)^(Nat.log 2 n)≤n := by
    exact_mod_cast Nat.pow_log_le_self 2 hn0.ne'
  have hlog := Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<2) _) hpower
  rw [Real.log_pow] at hlog
  have hquot : (Nat.log 2 n:ℝ)≤Real.log n/Real.log 2 := (le_div_iff₀ hlog2).mpr hlog
  have hquot' : (Nat.log 2 n:ℝ)≤(1/Real.log 2)*Real.log n := by
    simpa only [div_eq_mul_inv,one_mul,mul_comm] using hquot
  have hlogn : 0≤Real.log n := Real.log_nonneg hn1
  have hi : 0≤1/Real.log 2 := by positivity
  apply le_trans _ hsmall
  push_cast
  nlinarith

end TaylorGalois.RandomPolynomial
