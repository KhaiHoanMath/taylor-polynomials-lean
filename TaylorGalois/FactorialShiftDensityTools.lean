import TaylorGalois.FrequencyTransfer

/-! # Elementary frequency lemmas for the shifted-section exceptional sets -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Mittag.DensityTools
open Finset Filter Topology Frequency
open scoped Classical

theorem frequency_zero_of_reciprocal_count (S : Set ℕ)
    (h : ∀ d : ℕ, 0 < d → ∀ᶠ X : ℕ in atTop,
      d*((Icc 3 X).filter (fun n => n ∈ S)).card < X) :
    Tendsto (freq S) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun X => ha.trans_le (by rw [freq_eq_card]; positivity)
  · intro b hb
    obtain ⟨d,hd⟩ := exists_nat_gt (1/b)
    have hdpos : 0 < d := by
      have : (0:ℝ) < d := (one_div_pos.mpr hb).trans hd
      exact_mod_cast this
    filter_upwards [h d hdpos,eventually_gt_atTop 0] with X hX hXpos
    rw [freq_eq_card]
    have hcard : (d:ℝ)*(((Icc 3 X).filter (fun n => n ∈ S)).card:ℝ) < X := by
      exact_mod_cast hX
    have hdreal : (0:ℝ) < d := by exact_mod_cast hdpos
    have hXreal : (0:ℝ) < X := by exact_mod_cast hXpos
    calc
      _ < 1/(d:ℝ) := (div_lt_div_iff₀ hXreal hdreal).mpr (by nlinarith)
      _ < b := (div_lt_iff₀ hdreal).mpr (by
        have ht := (div_lt_iff₀ hb).mp hd
        nlinarith)

theorem frequency_zero_of_subset {S T : Set ℕ} (hST : S ⊆ T)
    (hT : Tendsto (freq T) atTop (𝓝 0)) :
    Tendsto (freq S) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
    (Eventually.of_forall fun X => by rw [freq_eq_card]; positivity) ?_
  apply Eventually.of_forall
  intro X
  rw [freq_eq_card,freq_eq_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  exact mem_filter.mpr ⟨(mem_filter.mp hn).1,hST (mem_filter.mp hn).2⟩

theorem frequency_zero_of_eventually_subset {S T : Set ℕ}
    (hST : ∀ᶠ n : ℕ in atTop, n ∈ S → n ∈ T)
    (hT : Tendsto (freq T) atTop (𝓝 0)) :
    Tendsto (freq S) atTop (𝓝 0) := by
  have he : ∀ᶠ n : ℕ in atTop, n ∈ S ↔ n ∈ S ∩ T := by
    filter_upwards [hST] with n hn
    exact ⟨fun hs => ⟨hs,hn hs⟩,And.left⟩
  exact tendsto_of_error (tendsto_freq_sub_of_eventuallyEq he)
    (frequency_zero_of_subset Set.inter_subset_right hT)

theorem frequency_union_zero {S T : Set ℕ}
    (hS : Tendsto (freq S) atTop (𝓝 0))
    (hT : Tendsto (freq T) atTop (𝓝 0)) :
    Tendsto (freq (S ∪ T)) atTop (𝓝 0) := by
  -- Match the classical predicate instance fixed in `freq_eq_card`.
  let : DecidablePred (fun n : ℕ => n ∈ S ∪ T) :=
    fun _ => Classical.propDecidable _
  have hsum : Tendsto (fun X => freq S X+freq T X) atTop (𝓝 0) := by
    simpa using hS.add hT
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun X => by rw [freq_eq_card]; positivity) ?_
  apply Eventually.of_forall
  intro X
  rw [freq_eq_card,freq_eq_card,freq_eq_card,←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro n hn
  obtain ⟨hbase, hmem⟩ := mem_filter.mp hn
  rcases hmem with hS | hT
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hbase, hS⟩))
  · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hbase, hT⟩))

theorem frequency_one_of_complement_zero {S : Set ℕ}
    (ht : Tendsto (freq Sᶜ) atTop (𝓝 0)) : Tendsto (freq S) atTop (𝓝 1) := by
  have hp : Tendsto (proportion Sᶜ) atTop (𝓝 0) := by
    simpa only [sub_sub_cancel,sub_zero] using ht.sub
      (tendsto_freq_proportion (S := Sᶜ) (B := Sᶜ)
        (Eventually.of_forall fun _ => Iff.rfl))
  have hc : Tendsto (proportion S) atTop (𝓝 1) := by
    have hlim : Tendsto (fun n => 1-proportion Sᶜ n) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub hp
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simpa only [compl_compl] using (proportion_compl Sᶜ hn).symm
  exact tendsto_of_error (tendsto_freq_proportion
    (S := S) (B := S) (Eventually.of_forall fun _ => Iff.rfl)) hc

end TaylorGalois.Mittag.DensityTools
