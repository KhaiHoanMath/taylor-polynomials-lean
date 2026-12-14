import TaylorGalois.FactorialShiftGaloisParity

/-! # A lower natural-density bound for all positive shifts -/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Mittag
open Polynomial Filter Topology Frequency
open scoped Classical

theorem shifted_symmetric_two_three_frequency_half {s : ℕ} (hs : 0 < s) :
    Tendsto (freq {n | Means.symmetric (shiftedExpSection s n) ∧
      (n % 4 = 2 ∨ n % 4 = 3)}) atTop (𝓝 (1/2)) := by
  let I : Set ℕ := {n | n % 4 = 2 ∨ n % 4 = 3}
  let D : Set ℕ := {n | Means.symmetric (shiftedExpSection s n) ∧ n ∈ I}
  have hm : Tendsto (freq (mismatch D I)) atTop (𝓝 0) := by
    apply Factorial.frequency_zero_of_eventually_shifted_smooth
      (s := s) (K := (4*s+300)+s+1)
    filter_upwards [shifted_eventually_symmetric_of_degree_mod_four hs,
      shifted_reducible_eventually_bounded_factor s] with n hn hb hbad
    apply bounded_factor_shift_smooth
    apply hb
    intro hi
    apply hbad
    change (Means.symmetric (shiftedExpSection s n) ∧ n ∈ I) ↔ n ∈ I
    exact ⟨And.right,fun hI => ⟨hn hI hi,hI⟩⟩
  have hmp : Tendsto (proportion (mismatch D I)) atTop (𝓝 0) := by
    simpa only [sub_sub_cancel,sub_zero] using hm.sub
      (tendsto_freq_proportion (S := mismatch D I) (B := mismatch D I)
        (Eventually.of_forall fun _ => Iff.rfl))
  have hI : Tendsto (proportion I) atTop (𝓝 (1/2)) := by
    have H := periodic_density (by decide : 0 < 4) ({2,3} : Finset ℕ) (by decide)
    norm_num at H
    exact H
  have herr : Tendsto (fun N => proportion D N-proportion I N) atTop (𝓝 0) := by
    simpa only [Set.univ_inter] using intersection_error Set.univ hmp
  exact tendsto_of_error (tendsto_freq_proportion (S := D) (B := D)
    (Eventually.of_forall fun _ => Iff.rfl)) (tendsto_of_error herr hI)

/-- The lower natural density of full symmetric sections is at least
one half for every positive shift. -/
theorem shifted_symmetric_frequency_lower_half {s : ℕ} (hs : 0 < s)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 1/2-ε < freq (Means.S (shiftedExpSection s)) N := by
  have h := (shifted_symmetric_two_three_frequency_half hs).eventually
    (lt_mem_nhds (show (1/2:ℝ)-ε < 1/2 by linarith))
  filter_upwards [h] with N hN
  apply hN.trans_le
  rw [freq_eq_card,freq_eq_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter,Set.mem_setOf_eq] at hj ⊢
  exact ⟨hj.1,hj.2.1⟩

end TaylorGalois.Mittag
