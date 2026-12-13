import TaylorGalois.RandomDyadicWindows
import TaylorGalois.RandomCommonDegreeOrder
import TaylorGalois.RandomSublinearDiscrepancy

/-! # Uniform degree budgets for dyadic common-factor windows -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 300000
namespace TaylorGalois.RandomPolynomial
open Filter
open scoped Classical Topology

def smoothWindowCutoff (n K : ℕ) : ℕ :=
  ⌊(K:ℝ)^(19/20:ℝ)/(1000*(1+Real.log n))⌋₊

def smoothWindowBudget (ℓ : ℕ) : ℕ :=
  smoothDegreeCap ℓ+2*commonDegreeSieveOrder ℓ*ℓ

theorem smoothWindowCutoff_upper {n K : ℕ} (hn : 1 ≤ n) (hK : K ≤ n) :
    smoothWindowCutoff n K ≤ n := by
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn
  have hlog : 0≤Real.log n := Real.log_nonneg hnR
  have hden : 1≤1000*(1+Real.log n) := by linarith
  have hpow : (K:ℝ)^(19/20:ℝ) ≤ n := by
    calc
      _ ≤ (n:ℝ)^(19/20:ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hK) (by norm_num)
      _ ≤ (n:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
      _ = _ := Real.rpow_one _
  have hf : (smoothWindowCutoff n K:ℝ) ≤
      (K:ℝ)^(19/20:ℝ)/(1000*(1+Real.log n)) := Nat.floor_le (by positivity)
  have hd := div_le_self (Real.rpow_nonneg (Nat.cast_nonneg K) (19/20:ℝ)) hden
  exact_mod_cast hf.trans (hd.trans hpow)

theorem smoothWindowCutoff_relative_lower {n K : ℕ}
    (hℓ : 2 ≤ smoothWindowCutoff n K) :
    (K:ℝ)^(19/20:ℝ)/(2000*(1+Real.log n)) ≤ (smoothWindowCutoff n K:ℝ) := by
  have hf := Nat.lt_floor_add_one ((K:ℝ)^(19/20:ℝ)/(1000*(1+Real.log n)))
  have hcast : (2:ℝ) ≤ smoothWindowCutoff n K := by exact_mod_cast hℓ
  have he : (K:ℝ)^(19/20:ℝ)/(2000*(1+Real.log n)) =
      ((K:ℝ)^(19/20:ℝ)/(1000*(1+Real.log n)))/2 := by
    rw [div_div]
    congr 1
    ring
  rw [he]
  change (K:ℝ)^(19/20:ℝ)/(1000*(1+Real.log n)) <
    (smoothWindowCutoff n K:ℝ)+1 at hf
  linarith

/-- One finite estimate controls the smooth-degree cap and the Brun terms. -/
theorem smoothWindowBudget_bound {n K : ℕ} (hn : 1 ≤ n) (hK : K ≤ n)
    (hℓ : 1 ≤ smoothWindowCutoff n K) :
    (smoothWindowBudget (smoothWindowCutoff n K):ℝ) ≤
      (27/1000:ℝ)*(K:ℝ)^(19/20:ℝ)+1 := by
  let ℓ := smoothWindowCutoff n K
  have hℓn : ℓ≤n := smoothWindowCutoff_upper hn hK
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn
  have hℓR : (1:ℝ)≤ℓ := by exact_mod_cast hℓ
  have hℓpos : (0:ℝ)<ℓ := lt_of_lt_of_le zero_lt_one hℓR
  have hlog : 0≤Real.log n := Real.log_nonneg hnR
  have hlogℓ : 0≤Real.log ℓ := Real.log_nonneg hℓR
  have hlogle : Real.log ℓ≤Real.log n := Real.log_le_log hℓpos (by exact_mod_cast hℓn)
  have hs : (smoothDegreeCap ℓ:ℝ) ≤ (ℓ:ℝ)*Real.log ℓ/100+1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hv : (commonDegreeSieveOrder ℓ:ℝ) ≤ 12*(1+Real.log ℓ)+1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hf : (ℓ:ℝ) ≤ (K:ℝ)^(19/20:ℝ)/(1000*(1+Real.log n)) :=
    Nat.floor_le (by positivity)
  have hden : 0<1000*(1+Real.log n) := by positivity
  have hcap := (le_div_iff₀ hden).mp hf
  have hlogmul := mul_le_mul_of_nonneg_left hlogle hℓpos.le
  have hvmul := mul_le_mul_of_nonneg_right hv hℓpos.le
  change ((smoothDegreeCap ℓ+2*commonDegreeSieveOrder ℓ*ℓ:ℕ):ℝ) ≤ _
  push_cast
  nlinarith

/-- One threshold works for every window and every logarithmic X-adic shift. -/
theorem eventually_smoothWindow_budgets (C : ℝ) (hC : 0<C) :
    ∀ᶠ n : ℕ in atTop, ∀ K : ℕ, ⌊(n:ℝ)^(1/10:ℝ)⌋₊+1 ≤ K → K≤n →
      let ℓ := smoothWindowCutoff n K
      let σ := ⌈C*(1+Real.log n)⌉₊
      800≤ℓ ∧ 1000≤Real.log ℓ ∧
      smoothWindowBudget ℓ+σ≤K ∧
      smoothWindowBudget ℓ≤⌈(n:ℝ)^(24/25:ℝ)⌉₊ := by
  have htop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<9/100)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop)
  have hcut := tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop))
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (eventually_ceil_rpow_le_linear_slack (by norm_num : (19/20:ℝ)<1))
  filter_upwards [eventually_smooth_window_lower,htop.eventually_ge_atTop (Real.exp 1000),
    hcut.eventually_ge_atTop (max N 4000),
    eventually_const_log_le_rpow (2*C+2) (by norm_num : (0:ℝ)<9/100),
    eventually_ge_atTop 1] with n hlower hlarge hstart hshift hn K hK hKn
  let ℓ := smoothWindowCutoff n K
  let σ := ⌈C*(1+Real.log n)⌉₊
  change max N 4000 ≤ ⌊(n:ℝ)^(1/10:ℝ)⌋₊ at hstart
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn
  have hlog : 0≤Real.log n := Real.log_nonneg hnR
  have hlow : (n:ℝ)^(9/100:ℝ)≤ℓ := hlower K hK
  have he : Real.exp 1000 ≤ (ℓ:ℝ) := hlarge.trans hlow
  have hℓpos : (0:ℝ)<ℓ := (Real.exp_pos _).trans_le he
  have hℓlog : 1000≤Real.log ℓ := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1000) he
  have hℓ800 : 800≤ℓ := by
    have hh := Real.add_one_le_exp (1000:ℝ)
    have : (800:ℝ)≤ℓ := by linarith
    exact_mod_cast this
  have hKlarge : 4000≤K := by have := (le_max_right N 4000).trans hstart; omega
  have hKN : N≤K := by have := (le_max_left N 4000).trans hstart; omega
  have hpower : (K:ℝ)^(19/20:ℝ) ≤ (K:ℝ)/2000 := by
    have hceil := (Nat.le_div_iff_mul_le (by decide : 0<2000)).mp (hN K hKN)
    have hceilR : (⌈(K:ℝ)^(19/20:ℝ)⌉₊:ℝ)*2000 ≤ K := by exact_mod_cast hceil
    have hh := Nat.le_ceil ((K:ℝ)^(19/20:ℝ))
    linarith
  have hbudget : (smoothWindowBudget ℓ:ℝ) ≤ (K:ℝ)/1000 := by
    have hb := smoothWindowBudget_bound hn hKn (by omega : 1≤ℓ)
    have hKR : (4000:ℝ)≤K := by exact_mod_cast hKlarge
    change (smoothWindowBudget ℓ:ℝ)≤_ at hb
    nlinarith
  have hσ : (σ:ℝ)≤(K:ℝ)/2 := by
    have hc : (σ:ℝ)≤C*(1+Real.log n)+1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hbase : (n:ℝ)^(1/10:ℝ)≤K := (Nat.lt_floor_add_one _).le.trans
      (by exact_mod_cast hK)
    have hpowK : (n:ℝ)^(9/100:ℝ)≤K :=
      (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num : (9/100:ℝ)≤1/10)).trans hbase
    nlinarith
  refine ⟨hℓ800,hℓlog,?_,?_⟩
  · have : ((smoothWindowBudget ℓ+σ:ℕ):ℝ)≤K := by push_cast; linarith
    exact_mod_cast this
  · have hb := smoothWindowBudget_bound hn hKn (by omega : 1≤ℓ)
    have hx : (800:ℝ)≤(K:ℝ)^(19/20:ℝ) := by
      have hf : (ℓ:ℝ)≤(K:ℝ)^(19/20:ℝ)/(1000*(1+Real.log n)) := Nat.floor_le (by positivity)
      exact (show (800:ℝ)≤ℓ by exact_mod_cast hℓ800).trans
        (hf.trans (div_le_self (by positivity) (by linarith)))
    have hsmall : (smoothWindowBudget ℓ:ℝ) ≤ (K:ℝ)^(19/20:ℝ) := by linarith
    have hbnd : (smoothWindowBudget ℓ:ℝ) ≤ (n:ℝ)^(24/25:ℝ) :=
      hsmall.trans ((Real.rpow_le_rpow (Nat.cast_nonneg K) (by exact_mod_cast hKn) (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num : (19/20:ℝ)≤24/25)))
    exact_mod_cast hbnd.trans (Nat.le_ceil ((n:ℝ)^(24/25:ℝ)))

/-- A power lower bound for the window cutoff avoids logarithmic losses
inside the main-term estimate. -/
theorem eventually_smoothWindow_power_lower :
    ∀ᶠ n : ℕ in atTop, ∀ K : ℕ, ⌊(n:ℝ)^(1/10:ℝ)⌋₊+1≤K →
      (K:ℝ)^(47/50:ℝ)≤(smoothWindowCutoff n K:ℝ) := by
  have htop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<9/100)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [eventually_smooth_window_lower,htop.eventually_ge_atTop 2,
    eventually_const_log_le_rpow 2000 (by norm_num : (0:ℝ)<1/1000),
    eventually_ge_atTop 1] with n hlower hlarge hlog hn K hK
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn
  have hnpos : (0:ℝ)<n := lt_of_lt_of_le zero_lt_one hnR
  have hKpos : (0:ℝ)<K := by exact_mod_cast (by omega : 0<K)
  have hlog0 : 0≤Real.log n := Real.log_nonneg hnR
  have hℓ : 2≤smoothWindowCutoff n K := by
    have hh : (2:ℝ)≤smoothWindowCutoff n K := hlarge.trans (hlower K hK)
    exact_mod_cast hh
  have hbase : (n:ℝ)^(1/10:ℝ)≤K := (Nat.lt_floor_add_one _).le.trans
    (by exact_mod_cast hK)
  have hpower : (n:ℝ)^(1/1000:ℝ)≤(K:ℝ)^(1/100:ℝ) := by
    calc
      _ = ((n:ℝ)^(1/10:ℝ))^(1/100:ℝ) := by rw [←Real.rpow_mul hnpos.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hbase (by norm_num)
  apply le_trans _ (smoothWindowCutoff_relative_lower hℓ)
  apply (le_div_iff₀ (by positivity : 0<2000*(1+Real.log n))).mpr
  calc
    _ ≤ (K:ℝ)^(47/50:ℝ)*(K:ℝ)^(1/100:ℝ) :=
      mul_le_mul_of_nonneg_left (hlog.trans hpower) (by positivity)
    _ = _ := by rw [←Real.rpow_add hKpos]; norm_num

end TaylorGalois.RandomPolynomial
