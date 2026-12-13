import TaylorGalois.RandomIntegerFactorCandidates
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Power-saving exclusion of noncyclotomic factors up to n^(1/10)

The sparse-coordinate decay beats the exponential-in-D² candidate count.
The proof keeps natural floor and ceiling operations and yields every
inverse-polynomial decay rate for the actual finite iid probability.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset Filter Asymptotics
open scoped BigOperators Classical Topology

/-- The conventional small-degree cutoff in the random-polynomial sieve. -/
def smallIntegerFactorCutoff (n : ℕ) : ℕ := ⌊(n:ℝ)^(1/10:ℝ)⌋₊

theorem smallIntegerFactorCutoff_tendsto : Tendsto smallIntegerFactorCutoff atTop atTop := by
  exact tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp
    tendsto_natCast_atTop_atTop)

theorem smallIntegerFactorCutoff_power_bounds (n : ℕ) :
    (smallIntegerFactorCutoff n)^10≤n ∧ n≤(smallIntegerFactorCutoff n+1)^10 := by
  let x := (n:ℝ)^(1/10:ℝ)
  have hx : 0≤x := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hpow : x^10=(n:ℝ) := by
    dsimp [x]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  have hlo := pow_le_pow_left₀ (Nat.cast_nonneg (smallIntegerFactorCutoff n))
    (Nat.floor_le hx) 10
  have hhi := pow_le_pow_left₀ hx (Nat.lt_floor_add_one x).le 10
  rw [hpow] at hlo hhi
  constructor
  · exact_mod_cast hlo
  · exact_mod_cast hhi

private theorem eventually_log_cube_le_cutoff :
    ∀ᶠ n : ℕ in atTop, Real.log (n:ℝ)^3≤(smallIntegerFactorCutoff n:ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (3:ℝ)
    (by norm_num : (0:ℝ)<1/10)).comp_tendsto
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have hlim : Tendsto (fun n : ℕ => Real.log (n:ℝ)^3/(n:ℝ)^(1/10:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_ofNat] using h.tendsto_div_nhds_zero
  have htop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [hlim.eventually_le_const (by norm_num : (0:ℝ)<1/2),
    htop.eventually_ge_atTop 2] with n hn hx
  change 2≤(n:ℝ)^(1/10:ℝ) at hx
  have hxpos : 0<(n:ℝ)^(1/10:ℝ) := by linarith
  have hsmall := (div_le_iff₀ hxpos).mp hn
  have hfloor := Nat.lt_floor_add_one ((n:ℝ)^(1/10:ℝ))
  change (n:ℝ)^(1/10:ℝ)<(smallIntegerFactorCutoff n:ℝ)+1 at hfloor
  linarith

/-- Numerical transfer of the sparse-coordinate estimate to every polynomial
rate. Its application below supplies the actual probability bound. -/
theorem rapid_decay_of_small_integer_factor_bound (f : ℕ → ℝ)
    (hf : ∀ n,0≤f n) {ρ K C : ℝ} (hρ : 0<ρ) (hρ1 : ρ<1) (hK : 0<K)
    {N : ℕ} (hbound : ∀ n : ℕ, N≤n → 1≤smallIntegerFactorCutoff n →
      smallIntegerFactorCutoff n≤n →
      f n≤Real.exp (C*(smallIntegerFactorCutoff n:ℝ)^2)*
        ρ^(n/⌈K*(smallIntegerFactorCutoff n:ℝ)*Real.log (n:ℝ)^3⌉₊))
    (r : ℕ) : Tendsto (fun n : ℕ => (n:ℝ)^r*f n) atTop (𝓝 0) := by
  obtain ⟨t,ht⟩ := exists_pow_lt_of_lt_one (Real.exp_pos (-C)) hρ1
  let T : ℕ := ⌈K⌉₊+1
  have hT : 0<T := by omega
  have hKT : K≤(T:ℝ) := (Nat.le_ceil K).trans (by simp [T])
  let s : ℝ := Real.exp C*ρ^t
  have hs : 0≤s := by positivity
  have hs1 : s<1 := by
    calc
      _ < Real.exp C*Real.exp (-C) := mul_lt_mul_of_pos_left ht (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add]; simp
  let b := smallIntegerFactorCutoff
  have hlim : Tendsto (fun n : ℕ => (2:ℝ)^(10*r)*(b n:ℝ)^(10*r)*s^(b n))
      atTop (𝓝 0) := by
    have hh := (tendsto_pow_const_mul_const_pow_of_lt_one (10*r) hs hs1).comp
      smallIntegerFactorCutoff_tendsto
    simpa only [Function.comp_def,mul_zero,mul_assoc] using hh.const_mul ((2:ℝ)^(10*r))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun n => mul_nonneg (by positivity) (hf n)
  · filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 2,
      eventually_log_cube_le_cutoff,
      smallIntegerFactorCutoff_tendsto.eventually_ge_atTop (max 1 (T*t))] with n hn hn2 hlog hb
    have hb1 : 1≤b n := (le_max_left _ _).trans hb
    have hbt : T*t≤b n := (le_max_right _ _).trans hb
    have hb0 : 0<b n := by omega
    have hbR : (0:ℝ)<b n := by exact_mod_cast hb0
    have hbN : b n≤n := by
      have hh := (smallIntegerFactorCutoff_power_bounds n).1
      have hpow : b n≤(b n)^10 := Nat.le_pow (by omega)
      exact hpow.trans hh
    have hln : 0<Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn2)
    let q := ⌈K*(b n:ℝ)*Real.log (n:ℝ)^3⌉₊
    have hq : 0<q := by
      apply Nat.ceil_pos.mpr
      positivity
    have hqbound : q≤T*(b n)^2 := by
      apply Nat.ceil_le.mpr
      change K*(b n:ℝ)*Real.log (n:ℝ)^3≤((T*(b n)^2:ℕ):ℝ)
      push_cast
      calc
        _ ≤ K*(b n:ℝ)*(b n:ℝ) := mul_le_mul_of_nonneg_left hlog (by positivity)
        _ ≤ (T:ℝ)*(b n:ℝ)^2 := by nlinarith
    have hcount : t*(b n)^2≤n/q := by
      apply (Nat.le_div_iff_mul_le hq).mpr
      have hsmall : T*t≤(b n)^6 := hbt.trans (Nat.le_pow (by omega))
      calc
        t*(b n)^2*q ≤ t*(b n)^2*(T*(b n)^2) := Nat.mul_le_mul_left _ hqbound
        _ = (T*t)*(b n)^4 := by ring
        _ ≤ (b n)^6*(b n)^4 := Nat.mul_le_mul_right _ hsmall
        _ = (b n)^10 := by rw [← pow_add]
        _ ≤ n := (smallIntegerFactorCutoff_power_bounds n).1
    have hfn := hbound n hn hb1 hbN
    have hfinal : f n≤s^(b n) := by
      calc
        f n ≤ Real.exp (C*(b n:ℝ)^2)*ρ^(t*(b n)^2) := hfn.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hρ1.le hcount)
            (Real.exp_pos _).le)
        _ = s^((b n)^2) := by
          dsimp [s]
          rw [mul_pow,pow_mul]
          congr 1
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        _ ≤ s^(b n) := pow_le_pow_of_le_one hs hs1.le (by simpa only [pow_two] using Nat.le_mul_self (b n))
    have hnupper : (n:ℝ)≤(2*(b n:ℝ))^10 := by
      have hh : (n:ℝ)≤((b n:ℝ)+1)^10 := by exact_mod_cast (smallIntegerFactorCutoff_power_bounds n).2
      apply hh.trans
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show b n+1≤2*b n by omega)) _
    calc
      (n:ℝ)^r*f n ≤ (n:ℝ)^r*s^(b n) :=
        mul_le_mul_of_nonneg_left hfinal (by positivity)
      _ ≤ ((2*(b n:ℝ))^10)^r*s^(b n) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg n) hnupper r)
          (pow_nonneg hs _)
      _ = _ := by simp only [← pow_mul,mul_pow,mul_assoc]

end TaylorGalois.RandomPolynomial
