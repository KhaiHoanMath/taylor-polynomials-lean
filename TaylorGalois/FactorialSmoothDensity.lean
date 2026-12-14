import TaylorGalois.Frequency
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Analysis.Real.Sqrt

/-!
# A quantitative density bound for shifted smooth numbers

This elementary square-root estimate supplies the exceptional-set
estimates used for bounded-degree factors of factorial sections.
-/

noncomputable section
namespace TaylorGalois.Factorial
open Finset Filter Topology Frequency
open scoped Classical

/-- Translation is injective, so the smooth-number bound also counts
shifted inputs, with its exact constant. -/
theorem shifted_smooth_count (s K N : ℕ) :
    ((Icc 1 N).filter (fun n => n+s ∈ Nat.smoothNumbers K)).card ≤
      2^K.primesBelow.card*(N+s).sqrt := by
  classical
  refine le_trans ?_ (Nat.smoothNumbersUpTo_card_le (N+s) K)
  apply card_le_card_of_injOn (fun n => n+s)
  · intro n hn
    have hn' := mem_filter.mp hn
    exact Nat.mem_smoothNumbersUpTo.mpr
      ⟨Nat.add_le_add_right (mem_Icc.mp hn'.1).2 s,hn'.2⟩
  · intro x hx y hy hxy
    exact Nat.add_right_cancel hxy

/-- The frequency of shifted integers supported on a fixed finite set
of primes tends to zero. -/
theorem shifted_smooth_frequency_zero (s K : ℕ) :
    Tendsto (freq {n | n+s ∈ Nat.smoothNumbers K}) atTop (𝓝 0) := by
  classical
  let C : ℝ := (2^K.primesBelow.card : ℕ)*Real.sqrt 2
  have hlim : Tendsto (fun n : ℕ => C/(Real.sqrt (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => by rw [freq_eq_card]; positivity) ?_
  filter_upwards [eventually_ge_atTop s] with n hn
  rw [freq_eq_card]
  simp only [Set.mem_ofPred_eq]
  have hcount : (((Icc 3 n).filter (fun j => j+s ∈ Nat.smoothNumbers K)).card : ℝ) ≤
      (2^K.primesBelow.card : ℕ)*Real.sqrt (2*(n : ℝ)) := by
    have hsub : ((Icc 3 n).filter (fun j => j+s ∈ Nat.smoothNumbers K)).card ≤
        ((Icc 1 n).filter (fun j => j+s ∈ Nat.smoothNumbers K)).card :=
      card_le_card (filter_subset_filter (fun j => j+s ∈ Nat.smoothNumbers K)
        (Icc_subset_Icc_left (by decide : 1 ≤ 3)))
    have hc := hsub.trans (shifted_smooth_count s K n)
    have hc' : (((Icc 3 n).filter (fun j => j+s ∈ Nat.smoothNumbers K)).card : ℝ) ≤
        (2^K.primesBelow.card : ℕ)*((n+s).sqrt : ℝ) := by exact_mod_cast hc
    refine hc'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt ?_)
    have hn' : (s : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    linarith
  refine (div_le_div_of_nonneg_right hcount (by positivity : (0 : ℝ) ≤ n)).trans_eq ?_
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  change ((2^K.primesBelow.card : ℕ) : ℝ)*(Real.sqrt 2*Real.sqrt (n : ℝ))/(n : ℝ)=_
  rw [←mul_assoc,mul_div_assoc,Real.sqrt_div_self']
  dsimp [C]
  ring

/-- Any set eventually contained in a translate of the smooth numbers
has frequency zero. Finite initial exceptions are harmless. -/
theorem frequency_zero_of_eventually_shifted_smooth {S : Set ℕ} {s K : ℕ}
    (hS : ∀ᶠ n in atTop, n ∈ S → n+s ∈ Nat.smoothNumbers K) :
    Tendsto (freq S) atTop (𝓝 0) := by
  classical
  let T : Set ℕ := {n | n+s ∈ Nat.smoothNumbers K}
  have he : ∀ᶠ n in atTop, n ∈ S ↔ n ∈ S ∩ T := by
    filter_upwards [hS] with n hn
    exact ⟨fun h => ⟨h,hn h⟩,And.left⟩
  apply tendsto_of_error (tendsto_freq_sub_of_eventuallyEq he)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (shifted_smooth_frequency_zero s K)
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
