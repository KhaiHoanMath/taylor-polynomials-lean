import TaylorGalois.FactorialSmoothDensity

/-! # Smooth-number density along positive arithmetic progressions -/

noncomputable section
namespace TaylorGalois.Factorial
open Finset Filter Topology Frequency
open scoped Classical

theorem affine_smooth_count {m : ℕ} (hm : 0 < m) (s K N : ℕ) :
    ((Icc 1 N).filter (fun n => m*n+s ∈ Nat.smoothNumbers K)).card ≤
      2^K.primesBelow.card*(m*N+s).sqrt := by
  classical
  refine le_trans ?_ (Nat.smoothNumbersUpTo_card_le (m*N+s) K)
  apply card_le_card_of_injOn (fun n => m*n+s)
  · intro n hn
    have hn' := mem_filter.mp hn
    exact Nat.mem_smoothNumbersUpTo.mpr
      ⟨Nat.add_le_add_right (Nat.mul_le_mul_left m (mem_Icc.mp hn'.1).2) s,hn'.2⟩
  · intro x hx y hy hxy
    exact Nat.mul_left_cancel hm (Nat.add_right_cancel hxy)

theorem affine_smooth_frequency_zero {m : ℕ} (hm : 0 < m) (s K : ℕ) :
    Tendsto (freq {n | m*n+s ∈ Nat.smoothNumbers K}) atTop (𝓝 0) := by
  classical
  let C : ℝ := (2^K.primesBelow.card : ℕ)*Real.sqrt (m+1 : ℝ)
  have hlim : Tendsto (fun n : ℕ => C/Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => by rw [freq_eq_card]; positivity) ?_
  filter_upwards [eventually_ge_atTop s] with n hn
  rw [freq_eq_card]
  simp only [Set.mem_ofPred_eq]
  have hcount : (((Icc 3 n).filter (fun j => m*j+s ∈ Nat.smoothNumbers K)).card : ℝ) ≤
      (2^K.primesBelow.card : ℕ)*Real.sqrt ((m+1 : ℝ)*n) := by
    have hsub : ((Icc 3 n).filter (fun j => m*j+s ∈ Nat.smoothNumbers K)).card ≤
        ((Icc 1 n).filter (fun j => m*j+s ∈ Nat.smoothNumbers K)).card :=
      card_le_card (filter_subset_filter _ (Icc_subset_Icc_left (by decide : 1 ≤ 3)))
    have hc := hsub.trans (affine_smooth_count hm s K n)
    have hc' : (((Icc 3 n).filter (fun j => m*j+s ∈ Nat.smoothNumbers K)).card : ℝ) ≤
        (2^K.primesBelow.card : ℕ)*((m*n+s).sqrt : ℝ) := by exact_mod_cast hc
    refine hc'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt ?_)
    have hn' : (s : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    nlinarith
  refine (div_le_div_of_nonneg_right hcount (by positivity : (0 : ℝ) ≤ n)).trans_eq ?_
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ m+1)]
  change ((2^K.primesBelow.card : ℕ) : ℝ)*(Real.sqrt (m+1 : ℝ)*Real.sqrt (n : ℝ))/(n : ℝ)=_
  rw [←mul_assoc,mul_div_assoc,Real.sqrt_div_self']
  dsimp [C]
  ring

theorem frequency_zero_of_eventually_affine_smooth {S : Set ℕ} {m s K : ℕ} (hm : 0 < m)
    (hS : ∀ᶠ n in atTop, n ∈ S → m*n+s ∈ Nat.smoothNumbers K) :
    Tendsto (freq S) atTop (𝓝 0) := by
  classical
  let T : Set ℕ := {n | m*n+s ∈ Nat.smoothNumbers K}
  have he : ∀ᶠ n in atTop, n ∈ S ↔ n ∈ S ∩ T := by
    filter_upwards [hS] with n hn
    exact ⟨fun h => ⟨h,hn h⟩,And.left⟩
  apply tendsto_of_error (tendsto_freq_sub_of_eventuallyEq he)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (affine_smooth_frequency_zero hm s K)
    (Eventually.of_forall fun n => by rw [freq_eq_card]; positivity) ?_
  apply Eventually.of_forall
  intro n
  rw [freq_eq_card,freq_eq_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro j hj
  simp only [mem_filter,Set.mem_inter_iff,Set.mem_ofPred_eq] at hj ⊢
  exact ⟨hj.1,hj.2.2⟩

end TaylorGalois.Factorial
