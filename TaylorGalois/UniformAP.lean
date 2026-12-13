import TaylorGalois.UniformAPAux
import BombieriVinogradov.Assembly.SiegelWalfisz.Main
import BombieriVinogradov.Proof.WeightedBombieriVinogradov.CharacterReduction.Pointwise
import BombieriVinogradov.Proof.PrimeCountingConversion.GlobalPrimePowerError

/-!
# Uniform prime supply in logarithmically growing moduli

The analytic input is the proved character-form Siegel--Walfisz theorem
from the pinned `BombieriVinogradov` dependency. Finite character
orthogonality, the explicit prime-power error, and the ordinary prime
number theorem give the exact uniform progression statement used by the
Taylor-polynomial logarithmic-saving arguments.
-/

namespace TaylorGalois.Extremal.UniformAP
open Filter Finset
open scoped Topology Classical
open BombieriVinogradov.WeightedBombieriVinogradov
open BombieriVinogradov.PrimeCountingConversion

theorem thetaProgression_eq (n m r : ℕ) :
    thetaProgressionNat n m (r : ZMod m) = thetaAP n m r := by
  simp only [thetaProgressionNat, thetaAP, Nat.primesLE_eq_filter_Icc_one,
    Finset.filter_filter, Finset.sum_filter, ZMod.natCast_eq_natCast_iff]

theorem thetaGlobal_eq (n : ℕ) :
    thetaGlobalNat n = ∑ p ∈ Nat.primesLE n, Real.log p := by
  rw [thetaGlobalNat_eq_chebyshevTheta, Chebyshev.theta_eq_sum_primesLE_log]

/-- Finite Fourier inversion and removal of higher prime powers. -/
theorem theta_error_bound {n m r : ℕ} [NeZero m] (hn : 2 ≤ n)
    (hr : r.Coprime m) {B : ℝ} (hB : 0 ≤ B)
    (hχ : ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 →
      ‖BombieriVinogradov.VaughanMeanValue.psiCharacterSum n m χ‖ ≤ B) :
    |(m.totient : ℝ) * thetaAP n m r - ∑ p ∈ Nat.primesLE n, Real.log p| ≤
      (m.totient : ℝ) * B + Real.log m * Real.log n / Real.log 2 +
      ((m.totient : ℝ) + 1) * (2 * Real.sqrt n * Real.log n) := by
  have hφ : (0 : ℝ) < m.totient := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime r m).mpr hr
  have hp := abs_psiProgression_sub_psiGlobal_div_totient_le u (by omega : 0 < n)
  rw [hu] at hp
  let S := ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ m)),
    ‖BombieriVinogradov.VaughanMeanValue.psiCharacterSum n m χ‖
  have hcard : (univ.erase (1 : DirichletCharacter ℂ m)).card ≤ m.totient := by
    calc
      _ ≤ (univ : Finset (DirichletCharacter ℂ m)).card := card_le_card (erase_subset _ _)
      _ = _ := by
        rw [card_univ, ← Nat.card_eq_fintype_card]
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m
  have hS : S ≤ (m.totient : ℝ) * B := by
    calc
      _ ≤ ∑ _χ ∈ (univ.erase (1 : DirichletCharacter ℂ m)), B :=
        sum_le_sum fun χ hχ' => hχ χ (mem_erase.mp hχ').1
      _ = ((univ.erase (1 : DirichletCharacter ℂ m)).card : ℝ) * B := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB
  have hψ : |(m.totient : ℝ) * psiProgression n m (r : ZMod m) - psiGlobal n| ≤
      (m.totient : ℝ) * B + Real.log m * Real.log n / Real.log 2 := by
    calc
      _ = (m.totient : ℝ) *
          |psiProgression n m (r : ZMod m) - psiGlobal n / (m.totient : ℝ)| := by
        calc
          _ = |(m.totient : ℝ) *
              (psiProgression n m (r : ZMod m) - psiGlobal n / (m.totient : ℝ))| := by
            congr 1
            field_simp [hφ.ne']
          _ = _ := by rw [abs_mul, abs_of_pos hφ]
      _ ≤ (m.totient : ℝ) *
          (S / (m.totient : ℝ) + Real.log m * Real.log n /
            ((m.totient : ℝ) * Real.log 2)) := mul_le_mul_of_nonneg_left hp hφ.le
      _ = S + Real.log m * Real.log n / Real.log 2 := by
        field_simp [hφ.ne', hlog2.ne']
      _ ≤ _ := add_le_add hS le_rfl
  have hP := progression_primePower_error_bounds n m (r : ZMod m)
  have hP' := progression_primePower_error_le (r : ZMod m) (by omega : 1 ≤ n)
  have hG := global_primePower_error_bounds (by omega : 1 ≤ n)
  rw [← thetaProgression_eq, ← thetaGlobal_eq]
  calc
    _ = |((m.totient : ℝ) * psiProgression n m (r : ZMod m) - psiGlobal n) -
        (m.totient : ℝ) * (psiProgression n m (r : ZMod m) -
          thetaProgressionNat n m (r : ZMod m)) + (psiGlobal n - thetaGlobalNat n)| := by
      congr 1
      ring
    _ ≤ |(m.totient : ℝ) * psiProgression n m (r : ZMod m) - psiGlobal n| +
        (m.totient : ℝ) * (psiProgression n m (r : ZMod m) -
          thetaProgressionNat n m (r : ZMod m)) + (psiGlobal n - thetaGlobalNat n) := by
      have h := (abs_add_le
        (((m.totient : ℝ) * psiProgression n m (r : ZMod m) - psiGlobal n) -
          (m.totient : ℝ) * (psiProgression n m (r : ZMod m) -
            thetaProgressionNat n m (r : ZMod m)))
        (psiGlobal n - thetaGlobalNat n)).trans
          (add_le_add (abs_sub _ _) le_rfl)
      simpa only [abs_of_nonneg (mul_nonneg hφ.le hP.1), abs_of_nonneg hG.1] using h
    _ ≤ ((m.totient : ℝ) * B + Real.log m * Real.log n / Real.log 2) +
        (m.totient : ℝ) * (2 * Real.sqrt n * Real.log n) +
        (2 * Real.sqrt n * Real.log n) :=
      add_le_add (add_le_add hψ (mul_le_mul_of_nonneg_left hP' hφ.le)) hG.2
    _ = _ := by ring

end TaylorGalois.Extremal.UniformAP

namespace TaylorGalois.Extremal
open Filter Finset UniformAP
open scoped Topology Classical

/-- The uniform prime number theorem required by this project, with no
unproved analytic hypothesis. -/
theorem uniformPNT : UniformPNT := by
  intro D A
  obtain ⟨a, ha, hSW⟩ := BombieriVinogradov.SiegelWalfisz.siegel_walfisz
  obtain ⟨C, hC, hχ⟩ := hSW ((D+1:ℕ):ℝ) (by positivity)
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hR := (log_power_self_tendsto (D+1)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  have hε := (errorScale_tendsto D C ha).eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < 1 / ((A:ℝ)+1)))
  filter_upwards [eventually_modulus_bound D, hR, hε,
      eventually_ge_atTop (2:ℕ), hlog.eventually (eventually_ge_atTop (1:ℝ))]
    with n hmod hRn hεn hn hlogn
  change 1 ≤ Real.log (n:ℝ) at hlogn
  intro m r hm hmm hr
  let : NeZero m := ⟨hm.ne'⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogn0 : 0 ≤ Real.log n := by linarith
  have hR1 : 1 ≤ (Real.log n)^(D+1) := one_le_pow₀ hlogn
  have hmR : (m:ℝ) ≤ (Real.log n)^(D+1) :=
    (show (m:ℝ) ≤ ((Nat.log 2 n + 1:ℕ):ℝ)^D by exact_mod_cast hmm).trans hmod
  have hRn' : (Real.log n)^(D+1) ≤ (n:ℝ) :=
    ((div_lt_one hn').mp hRn).le
  have hφR : (m.totient:ℝ) ≤ (Real.log n)^(D+1) :=
    (show (m.totient:ℝ) ≤ (m:ℝ) by exact_mod_cast Nat.totient_le m).trans hmR
  have hlogmn : Real.log m ≤ Real.log n :=
    Real.log_le_log (by exact_mod_cast hm) (hmR.trans hRn')
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc := theta_error_bound hn hr
    (show 0 ≤ C * ((n:ℝ) * Real.exp (-(a * Real.sqrt (Real.log n)))) by positivity)
    (fun χ hχ' => by
      simpa only [BombieriVinogradov.SiegelWalfisz.characterChebyshevSum] using
        hχ χ hχ' hn (by simpa only [Real.rpow_natCast] using hmR))
  have hcorr : Real.log m * Real.log n / Real.log 2 ≤
      (Real.log n)^2 / Real.log 2 := by
    apply div_le_div_of_nonneg_right _ hlog2.le
    nlinarith [mul_le_mul_of_nonneg_right hlogmn hlogn0]
  have hpow : ((m.totient:ℝ)+1) * (2 * Real.sqrt n * Real.log n) ≤
      4 * (Real.log n)^(D+1) * Real.sqrt n * Real.log n := by
    have hφ : (m.totient:ℝ)+1 ≤ 2 * (Real.log n)^(D+1) := by linarith
    calc
      _ ≤ (2 * (Real.log n)^(D+1)) * (2 * Real.sqrt n * Real.log n) :=
        mul_le_mul_of_nonneg_right hφ (by positivity)
      _ = _ := by ring
  have hc' := hc.trans (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right hφR (by positivity)) hcorr) hpow)
  have hglobal := (abs_sub_le ((m.totient:ℝ) * thetaAP n m r)
    (∑ p ∈ Nat.primesLE n, Real.log p) (n:ℝ)).trans (add_le_add hc' le_rfl)
  have hnormalized : |(m.totient:ℝ) * thetaAP n m r - (n:ℝ)| / (n:ℝ) ≤
      errorScale D C a n := by
    calc
      _ ≤ _ := div_le_div_of_nonneg_right hglobal hn'.le
      _ = _ := errorScale_normalization D C a (by omega)
  have hfinal := (div_le_div_iff₀ hn'
    (show (0:ℝ) < (A:ℝ)+1 by positivity)).mp (hnormalized.trans hεn.le)
  nlinarith [abs_nonneg ((m.totient:ℝ) * thetaAP n m r - (n:ℝ))]

/-- A prime in every required short relative window, simultaneously for
all moduli up to each fixed power of the logarithm. -/
theorem polylogPrimes {b : ℕ} (hb : 2 ≤ b) (C : ℝ) : PolylogPrimes b C :=
  uniformPNT.polylog hb C

end TaylorGalois.Extremal
