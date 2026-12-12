import TaylorGalois.CountFieldSievePower
import TaylorGalois.CountFieldGalois
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Frequency consequence of the short interval estimates

An exponent loss of one quarter suffices for density zero. Eventual
separability and degree at least two then identify the symmetric limit
and bound the two remaining frequencies by the exceptional frequency.
-/

namespace TaylorGalois.Sieve
open Finset Filter Topology Polynomial Frequency
open scoped Classical

variable {Bad : ℕ → Prop} {N c L : ℕ}

theorem freq_zero_of_windows (hL : 0 < L)
    (h : ∀ n ≥ N, ((Icc n (n+n/L)).filter Bad).card ≤ c*(Nat.log 2 n+1)^3*n.sqrt) :
    Tendsto (freq {n | Bad n}) atTop (𝓝 0) := by
  let C := powerConst N c L (1/4)
  have hlim : Tendsto (fun n : ℕ => C/(n:ℝ)^(1/4:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp
      tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => by rw [freq_eq_card]; positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hb := global_power_bound hL (by norm_num : (0:ℝ) < 1/4) h n
  have hc : (((Icc 3 n).filter Bad).card:ℝ) ≤ C * (n:ℝ)^(1/2+1/4:ℝ) :=
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _
      (Icc_subset_Icc_left (by decide : 1 ≤ 3))))).trans hb
  rw [freq_eq_card]
  refine (div_le_div_of_nonneg_right hc (by positivity : (0:ℝ) ≤ n)).trans_eq ?_
  rw [div_eq_div_iff (by positivity) (by positivity), mul_assoc,
    ← Real.rpow_add (by positivity : (0:ℝ) < n), show (1/2+1/4+1/4:ℝ) = 1 by norm_num,
    Real.rpow_one]

private theorem complement {T S : Set ℕ} (ht : Tendsto (freq T) atTop (𝓝 0))
    (hs : ∀ᶠ n in atTop, n ∈ S ↔ n ∉ T) : Tendsto (freq S) atTop (𝓝 1) := by
  have hp : Tendsto (proportion T) atTop (𝓝 0) := by
    simpa only [sub_sub_cancel, sub_zero] using ht.sub
      (tendsto_freq_proportion (S := T) (B := T) (Eventually.of_forall fun _ => Iff.rfl))
  have hc : Tendsto (proportion Tᶜ) atTop (𝓝 1) := by
    have hlim : Tendsto (fun n => 1 - proportion T n) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub hp
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (proportion_compl T hn).symm
  exact tendsto_of_error (tendsto_freq_proportion (B := Tᶜ) hs) hc

private theorem subevent {T S : Set ℕ} (ht : Tendsto (freq T) atTop (𝓝 0))
    (hs : ∀ᶠ n in atTop, n ∈ S → n ∈ T) : Tendsto (freq S) atTop (𝓝 0) := by
  have he : ∀ᶠ n in atTop, n ∈ S ↔ n ∈ S ∩ T := by
    filter_upwards [hs] with n hn
    exact ⟨fun h => ⟨h,hn h⟩,And.left⟩
  apply tendsto_of_error (tendsto_freq_sub_of_eventuallyEq he)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => by rw [freq_eq_card]; positivity) ?_
  apply Eventually.of_forall
  intro n
  rw [freq_eq_card, freq_eq_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  simp only [mem_filter, Set.mem_inter_iff] at hi ⊢
  exact ⟨hi.1,hi.2.2⟩

theorem triple_of_windows {K : Type*} [Field K] [CharZero K] {f : ℕ → K[X]}
    (hL : 0 < L)
    (h : ∀ n ≥ N, ((Icc n (n+n/L)).filter (fun m => Central.image (f m) ≠ ⊤)).card ≤
      c*(Nat.log 2 n+1)^3*n.sqrt)
    (hs : ∀ᶠ n in atTop, (f n).Separable ∧ 2 ≤ (f n).natDegree) :
    Tendsto (triple (Means.S f) (Means.A f) (Means.O f)) atTop (𝓝 (1,0,0)) := by
  have ht := freq_zero_of_windows (Bad := fun m => Central.image (f m) ≠ ⊤)
    (N := N) (c := c) hL (by
      intro n hn
      refine le_trans ?_ (h n hn)
      apply card_le_card
      intro i hi
      simp only [mem_filter] at hi ⊢
      exact hi)
  refine (complement ht ?_).prodMk_nhds ((subevent ht ?_).prodMk_nhds (subevent ht ?_))
  · filter_upwards [hs] with n hn
    change ((f n).Separable ∧ Central.image (f n) = ⊤) ↔ ¬ Central.image (f n) ≠ ⊤
    simp [hn.1]
  · filter_upwards [hs] with n hn ha
    exact fun htop => Binomial.CountField.alt_ne_top _ hn.1 hn.2 (ha.2.symm.trans htop)
  · filter_upwards [hs] with n hn ho
    exact fun htop => ho (Or.inl ⟨hn.1,htop⟩)

end TaylorGalois.Sieve
