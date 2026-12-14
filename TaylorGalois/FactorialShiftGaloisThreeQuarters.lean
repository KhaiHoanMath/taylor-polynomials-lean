import TaylorGalois.FactorialShiftGaloisOneFour

/-!
# Three-quarter lower density for full symmetric shifted sections

For every fixed positive factorial shift, the exact symmetric label has
frequency one separately on each of the three progressions `4k+1`,
`4k+2`, and `4k+3`. Their combined natural density is `3/4`, giving an
unconditional lower natural-density bound of `3/4` for all degrees.
No assertion about convergence on the remaining progression is used.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Mittag
open Polynomial Central Filter Topology Frequency
open scoped Classical

theorem shifted_nonzero_mod_four_subsequence_nonsymmetric_frequency_zero {s r : ℕ}
    (hs : 0 < s) (hr : r % 4 ≠ 0) :
    Tendsto (freq {k | ¬ Means.symmetric (shiftedExpSection s (4*k+r))})
      atTop (𝓝 0) := by
  apply shifted_affine_frequency_zero_of_eventually_reducible
    (s := s) (r := r) (by decide : 0 < 4)
  have ht : Tendsto (fun k : ℕ => 4*k+r) atTop atTop :=
    tendsto_atTop_mono (fun k => by change k ≤ 4*k+r; omega) tendsto_id
  filter_upwards [ht.eventually (shifted_eventually_symmetric_of_nonzero_mod_four hs)]
    with k hk hbad hi
  exact hbad (hk (by omega) hi)

theorem shifted_nonzero_mod_four_subsequence_symmetric_frequency_one {s r : ℕ}
    (hs : 0 < s) (hr : r % 4 ≠ 0) :
    Tendsto (freq (Means.S (fun k => shiftedExpSection s (4*k+r)))) atTop (𝓝 1) := by
  let S := Means.S (fun k => shiftedExpSection s (4*k+r))
  have ht : Tendsto (freq Sᶜ) atTop (𝓝 0) :=
    shifted_nonzero_mod_four_subsequence_nonsymmetric_frequency_zero hs hr
  have hp : Tendsto (proportion Sᶜ) atTop (𝓝 0) := by
    simpa only [sub_sub_cancel,sub_zero] using ht.sub
      (tendsto_freq_proportion (S := Sᶜ) (B := Sᶜ)
        (Eventually.of_forall fun _ => Iff.rfl))
  have hc : Tendsto (proportion S) atTop (𝓝 1) := by
    have hl : Tendsto (fun n => 1-proportion Sᶜ n) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hp
    apply hl.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simpa only [compl_compl] using (proportion_compl Sᶜ hn).symm
  exact tendsto_of_error (tendsto_freq_proportion
    (S := S) (B := S) (Eventually.of_forall fun _ => Iff.rfl)) hc

theorem shifted_nonzero_mod_four_subsequence_alternating_frequency_zero {s r : ℕ}
    (hs : 0 < s) (hr : r % 4 ≠ 0) :
    Tendsto (freq (Means.A (fun k => shiftedExpSection s (4*k+r)))) atTop (𝓝 0) := by
  apply shifted_affine_frequency_zero_of_eventually_reducible
    (s := s) (r := r) (by decide : 0 < 4)
  have ht : Tendsto (fun k : ℕ => 4*k+r) atTop atTop :=
    tendsto_atTop_mono (fun k => by change k ≤ 4*k+r; omega) tendsto_id
  filter_upwards [ht.eventually (shifted_eventually_symmetric_of_nonzero_mod_four hs),
    eventually_ge_atTop 8] with k hk hk8 ha hi
  have hd : (shiftedExpSection s (4*k+r)).natDegree = 4*k+r :=
    sectionPoly_degree_of_top (by norm_num)
  have H := Means.labels (shiftedExpSection s (4*k+r)) (by omega)
  exact (H.1.mp (hk (by omega) hi)).2 (H.2.mp ha).2

theorem shifted_nonzero_mod_four_subsequence_other_frequency_zero {s r : ℕ}
    (hs : 0 < s) (hr : r % 4 ≠ 0) :
    Tendsto (freq (Means.O (fun k => shiftedExpSection s (4*k+r)))) atTop (𝓝 0) := by
  apply shifted_affine_frequency_zero_of_eventually_reducible
    (s := s) (r := r) (by decide : 0 < 4)
  have ht : Tendsto (fun k : ℕ => 4*k+r) atTop atTop :=
    tendsto_atTop_mono (fun k => by change k ≤ 4*k+r; omega) tendsto_id
  filter_upwards [ht.eventually (shifted_eventually_symmetric_of_nonzero_mod_four hs)]
    with k hk ho hi
  exact ho (Or.inl (hk (by omega) hi))

theorem shifted_nonzero_mod_four_subsequence_frequencies {s r : ℕ}
    (hs : 0 < s) (hr : r % 4 ≠ 0) :
    Tendsto (triple (Means.S (fun k => shiftedExpSection s (4*k+r)))
      (Means.A (fun k => shiftedExpSection s (4*k+r)))
      (Means.O (fun k => shiftedExpSection s (4*k+r))))
      atTop (𝓝 (1,0,0)) :=
  (shifted_nonzero_mod_four_subsequence_symmetric_frequency_one hs hr).prodMk_nhds
    ((shifted_nonzero_mod_four_subsequence_alternating_frequency_zero hs hr).prodMk_nhds
      (shifted_nonzero_mod_four_subsequence_other_frequency_zero hs hr))


theorem shifted_symmetric_nonzero_mod_four_frequency_three_quarters {s : ℕ} (hs : 0 < s) :
    Tendsto (freq {n | Means.symmetric (shiftedExpSection s n) ∧
      (n % 4 ≠ 0)}) atTop (𝓝 (3/4)) := by
  let I : Set ℕ := {n | n % 4 ≠ 0}
  let D : Set ℕ := {n | Means.symmetric (shiftedExpSection s n) ∧ n ∈ I}
  have hm : Tendsto (freq (mismatch D I)) atTop (𝓝 0) := by
    apply Factorial.frequency_zero_of_eventually_shifted_smooth
      (s := s) (K := (4*s+300)+s+1)
    filter_upwards [shifted_eventually_symmetric_of_nonzero_mod_four hs,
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
  have hI : Tendsto (proportion I) atTop (𝓝 (3/4)) := by
    have H := periodic_density (by decide : 0 < 4) ({1,2,3} : Finset ℕ) (by decide)
    have hset : {n : ℕ | n%4 ∈ ({1,2,3} : Finset ℕ)} = I := by
      ext n
      simp only [I,Set.mem_setOf_eq,Finset.mem_insert,Finset.mem_singleton]
      omega
    rw [hset] at H
    norm_num at H
    exact H
  have herr : Tendsto (fun N => proportion D N-proportion I N) atTop (𝓝 0) := by
    simpa only [Set.univ_inter] using intersection_error Set.univ hmp
  exact tendsto_of_error (tendsto_freq_proportion (S := D) (B := D)
    (Eventually.of_forall fun _ => Iff.rfl)) (tendsto_of_error herr hI)

/-- The lower natural density of full symmetric sections is at least
three quarters for every positive shift. -/
theorem shifted_symmetric_frequency_lower_three_quarters {s : ℕ} (hs : 0 < s)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 3/4-ε < freq (Means.S (shiftedExpSection s)) N := by
  have h := (shifted_symmetric_nonzero_mod_four_frequency_three_quarters hs).eventually
    (lt_mem_nhds (show (3/4:ℝ)-ε < 3/4 by linarith))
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
