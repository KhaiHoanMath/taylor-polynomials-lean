import TaylorGalois.RandomRationalFactorEvents
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Dyadic degree windows for the common-factor sieve

Each positive degree is assigned to one dyadic window. A regularity
failure is paid once per window, rather than once per degree. The
number of windows is at most `log₂ n + 1`. The smooth cutoff is also
bounded below uniformly across the windows starting above n^(1/10).
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 300000
namespace TaylorGalois.RandomPolynomial
open Finset Filter Asymptotics
open scoped BigOperators Classical Topology

/-- Nonempty dyadic windows meeting the degree interval `[K,n]`. -/
def dyadicStages (K n : ℕ) : Finset ℕ :=
  (range (Nat.log 2 n+1)).filter (fun j => 2^j*K ≤ n)

theorem dyadicStages_card_le (K n : ℕ) :
    (dyadicStages K n).card ≤ Nat.log 2 n+1 := by
  exact (card_filter_le _ _).trans_eq (card_range _)

theorem dyadic_cover {K n k : ℕ} (hK : 0 < K) (hlo : K ≤ k) (hhi : k ≤ n) :
    ∃ j ∈ dyadicStages K n, 2^j*K ≤ k ∧ k < 2*(2^j*K) := by
  let j := Nat.log 2 (k/K)
  have hquot : 0 < k/K := Nat.div_pos hlo hK
  have hlow : 2^j*K ≤ k :=
    (Nat.le_div_iff_mul_le hK).mp (Nat.pow_log_le_self 2 hquot.ne')
  have hhigh : k < 2*(2^j*K) := by
    have h := (Nat.div_lt_iff_lt_mul hK).mp
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k/K))
    simpa only [Nat.pow_succ,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h
  have hj : j ≤ Nat.log 2 n := Nat.log_mono_right ((Nat.div_le_self k K).trans hhi)
  exact ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),hlow.trans hhi⟩,hlow,hhigh⟩

variable {Ω : Type*} [Fintype Ω]

/-- The regularity failure is charged once for the whole finite family. -/
theorem eventMass_exists_le_regularity {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (s : Finset ℕ) (E : ℕ → Ω → Prop) (R : Ω → Prop) :
    eventMass w (fun x => ∃ k ∈ s, E k x) ≤
      eventMass w (fun x => ¬R x) + ∑ k ∈ s,eventMass w (fun x => R x ∧ E k x) := by
  have he : eventMass w (fun x => ∃ k ∈ s, E k x) =
      eventMass w (fun x => (∃ k ∈ s,E k x) ∧ ¬R x) +
      eventMass w (fun x => R x ∧ ∃ k ∈ s,E k x) := by
    unfold eventMass
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases hR : R x <;> by_cases hE : ∃ k ∈ s,E k x <;> simp [hR,hE]
  rw [he]
  apply add_le_add
  · exact eventMass_mono hw (fun _ h => h.2)
  · apply eventMass_le_sum_of_cover hw s _ _
    rintro x ⟨hR,k,hk,hE⟩
    exact ⟨k,hk,hR,hE⟩

/-- A finite union bound adapted to one regularity event per dyadic
window. No independence of the degree events is required. -/
theorem eventMass_dyadic_windows {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    {K n : ℕ} (hK : 0 < K) (E : ℕ → Ω → Prop) (R : ℕ → Ω → Prop) :
    eventMass w (fun x => ∃ k, K ≤ k ∧ k ≤ n ∧ E k x) ≤
      ∑ j ∈ dyadicStages K n,
        (eventMass w (fun x => ¬R j x) +
          ∑ k ∈ Ico (2^j*K) (2*(2^j*K)),
            eventMass w (fun x => R j x ∧ k ≤ n ∧ E k x)) := by
  have hc := eventMass_le_sum_of_cover hw (dyadicStages K n)
    (fun x => ∃ k, K ≤ k ∧ k ≤ n ∧ E k x)
    (fun j x => ∃ k ∈ Ico (2^j*K) (2*(2^j*K)), k ≤ n ∧ E k x) (by
      rintro x ⟨k,hlo,hhi,hE⟩
      obtain ⟨j,hj,ha,hb⟩ := dyadic_cover hK hlo hhi
      exact ⟨j,hj,k,mem_Ico.mpr ⟨ha,hb⟩,hhi,hE⟩)
  exact hc.trans (sum_le_sum (fun j _ =>
    eventMass_exists_le_regularity hw _ (fun k x => k ≤ n ∧ E k x) (R j)))

/-- A logarithmic number of windows can be summed by a common bound. -/
theorem dyadic_sum_le {K n : ℕ} {B : ℝ} (hB : 0 ≤ B) (f : ℕ → ℝ)
    (hf : ∀ j ∈ dyadicStages K n, f j ≤ B) :
    (∑ j ∈ dyadicStages K n,f j) ≤ (Nat.log 2 n+1 : ℕ)*B := by
  calc
    _ ≤ ∑ _j ∈ dyadicStages K n,B := sum_le_sum hf
    _ = ((dyadicStages K n).card : ℝ)*B := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (dyadicStages_card_le K n)) hB

/-- A fixed multiple of `1+log n` is eventually smaller than any
positive power. This estimate is uniform in every later window index. -/
theorem eventually_const_log_le_rpow (C : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, C*(1+Real.log n) ≤ (n:ℝ)^a := by
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₀ : Tendsto (fun n : ℕ => ((n:ℝ)^a)⁻¹) atTop (𝓝 0) :=
    ((tendsto_rpow_atTop ha).comp hcast).inv_tendsto_atTop
  have h₁ : Tendsto (fun n : ℕ => Real.log n/(n:ℝ)^a) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero.comp hcast
  have hlim : Tendsto (fun n : ℕ => C*(1+Real.log n)/(n:ℝ)^a) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Pi.inv_apply,one_div,add_div,mul_div_assoc,add_zero,mul_zero] using
      (h₀.add h₁).const_mul C
  filter_upwards [hlim.eventually_le_const (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop 1] with n hn hn1
  have hpos : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  exact (div_le_one (Real.rpow_pos_of_pos hpos _)).mp hn

/-- Every dyadic window above n^(1/10) has a smooth cutoff at least
n^(9/100), once n is sufficiently large. The threshold is independent
of the window. -/
theorem eventually_smooth_window_lower :
    ∀ᶠ n : ℕ in atTop, ∀ K : ℕ, ⌊(n:ℝ)^(1/10:ℝ)⌋₊+1 ≤ K →
      (n:ℝ)^(9/100:ℝ) ≤
        (⌊(K:ℝ)^(19/20:ℝ)/(1000*(1+Real.log n))⌋₊ : ℝ) := by
  filter_upwards [eventually_const_log_le_rpow 2000 (by norm_num : (0:ℝ)<1/200),
    eventually_ge_atTop 1] with n hn hn1 K hK
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn1
  have hnpos : (0:ℝ)<n := lt_of_lt_of_le zero_lt_one hnR
  have hlog : 0≤Real.log n := Real.log_nonneg hnR
  have hden : 0<1000*(1+Real.log n) := by positivity
  have hbase : (n:ℝ)^(1/10:ℝ) ≤ K := (Nat.lt_floor_add_one _).le.trans
    (by exact_mod_cast hK)
  have hpow : (n:ℝ)^(19/200:ℝ) ≤ (K:ℝ)^(19/20:ℝ) := by
    calc
      _ = ((n:ℝ)^(1/10:ℝ))^(19/20:ℝ) := by
        rw [←Real.rpow_mul hnpos.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hbase (by norm_num)
  have hsmall : 2*(n:ℝ)^(9/100:ℝ) ≤
      (K:ℝ)^(19/20:ℝ)/(1000*(1+Real.log n)) := by
    apply (le_div_iff₀ hden).mpr
    calc
      _ = (n:ℝ)^(9/100:ℝ)*(2000*(1+Real.log n)) := by ring
      _ ≤ (n:ℝ)^(9/100:ℝ)*(n:ℝ)^(1/200:ℝ) :=
        mul_le_mul_of_nonneg_left hn (by positivity)
      _ = (n:ℝ)^(19/200:ℝ) := by rw [←Real.rpow_add hnpos]; norm_num
      _ ≤ _ := hpow
  have hx : 1 ≤ (n:ℝ)^(9/100:ℝ) := Real.one_le_rpow hnR (by norm_num)
  have hf := Nat.lt_floor_add_one ((K:ℝ)^(19/20:ℝ)/(1000*(1+Real.log n)))
  linarith

end TaylorGalois.RandomPolynomial
