import TaylorGalois.FactorialShiftGaloisConjugation
import TaylorGalois.FactorialShiftGaloisFrequency
import TaylorGalois.FactorialAffineSmoothDensity

/-!
# Full symmetric groups in the two real-sign degree classes

Every fixed positive shift, including every even positive shift, has
full symmetric group for a density-one set of indices in each of the
progressions `4k+2` and `4k+3`. These are densities in the progression
parameter, not merely alternating containment.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Mittag
open Polynomial Central Filter Topology Frequency
open scoped Classical

theorem shifted_eventually_symmetric_of_degree_mod_four {s : ℕ} (hs : 0 < s) :
    ∀ᶠ n : ℕ in atTop, (n % 4 = 2 ∨ n % 4 = 3) →
      Irreducible (shiftedExpSection s n) → Means.symmetric (shiftedExpSection s n) := by
  filter_upwards [shifted_eventually_alternating_of_irreducible hs] with n hn hmod hi
  let f := shiftedExpSection s n
  let : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) :=
    ⟨SplittingField.splits f⟩
  have hd : 0 < f.natDegree := by
    rw [show f.natDegree = n from sectionPoly_degree_of_top (by norm_num)]
    omega
  exact ⟨hi.separable,
    (Sign.galois_image_of_alternating_containment (E := f.SplittingField)
      f hi.separable hd (hn hi)).2
      (shifted_discr_nonsquare_of_two_three_mod_four s hmod hi.separable)⟩

theorem shifted_affine_frequency_zero_of_eventually_reducible
    {s m r : ℕ} (hm : 0 < m) {S : Set ℕ}
    (h : ∀ᶠ k : ℕ in atTop, k ∈ S →
      ¬ Irreducible (shiftedExpSection s (m*k+r))) :
    Tendsto (freq S) atTop (𝓝 0) := by
  apply Factorial.frequency_zero_of_eventually_affine_smooth
    (m := m) (s := r+s) (K := (4*s+300)+s+1) hm
  have ht : Tendsto (fun k : ℕ => m*k+r) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.le_mul_of_pos_left k hm).trans (Nat.le_add_right _ _))
      tendsto_id
  filter_upwards [h,ht.eventually (shifted_reducible_eventually_bounded_factor s)]
    with k hk hb hS
  simpa only [Nat.add_assoc] using bounded_factor_shift_smooth (hb (hk hS))

theorem shifted_parity_subsequence_nonsymmetric_frequency_zero {s r : ℕ}
    (hs : 0 < s) (hr : r % 4 = 2 ∨ r % 4 = 3) :
    Tendsto (freq {k | ¬ Means.symmetric (shiftedExpSection s (4*k+r))})
      atTop (𝓝 0) := by
  apply shifted_affine_frequency_zero_of_eventually_reducible
    (s := s) (r := r) (by decide : 0 < 4)
  have ht : Tendsto (fun k : ℕ => 4*k+r) atTop atTop :=
    tendsto_atTop_mono (fun k => by change k ≤ 4*k+r; omega) tendsto_id
  filter_upwards [ht.eventually (shifted_eventually_symmetric_of_degree_mod_four hs)]
    with k hk hbad hi
  exact hbad (hk (by omega) hi)

theorem shifted_parity_subsequence_symmetric_frequency_one {s r : ℕ}
    (hs : 0 < s) (hr : r % 4 = 2 ∨ r % 4 = 3) :
    Tendsto (freq (Means.S (fun k => shiftedExpSection s (4*k+r)))) atTop (𝓝 1) := by
  let S := Means.S (fun k => shiftedExpSection s (4*k+r))
  have ht : Tendsto (freq Sᶜ) atTop (𝓝 0) :=
    shifted_parity_subsequence_nonsymmetric_frequency_zero hs hr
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

theorem shifted_parity_subsequence_alternating_frequency_zero {s r : ℕ}
    (hs : 0 < s) (hr : r % 4 = 2 ∨ r % 4 = 3) :
    Tendsto (freq (Means.A (fun k => shiftedExpSection s (4*k+r)))) atTop (𝓝 0) := by
  apply shifted_affine_frequency_zero_of_eventually_reducible
    (s := s) (r := r) (by decide : 0 < 4)
  have ht : Tendsto (fun k : ℕ => 4*k+r) atTop atTop :=
    tendsto_atTop_mono (fun k => by change k ≤ 4*k+r; omega) tendsto_id
  filter_upwards [ht.eventually (shifted_eventually_symmetric_of_degree_mod_four hs),
    eventually_ge_atTop 8] with k hk hk8 ha hi
  have hd : (shiftedExpSection s (4*k+r)).natDegree = 4*k+r :=
    sectionPoly_degree_of_top (by norm_num)
  have H := Means.labels (shiftedExpSection s (4*k+r)) (by omega)
  exact (H.1.mp (hk (by omega) hi)).2 (H.2.mp ha).2

theorem shifted_parity_subsequence_other_frequency_zero {s r : ℕ}
    (hs : 0 < s) (hr : r % 4 = 2 ∨ r % 4 = 3) :
    Tendsto (freq (Means.O (fun k => shiftedExpSection s (4*k+r)))) atTop (𝓝 0) := by
  apply shifted_affine_frequency_zero_of_eventually_reducible
    (s := s) (r := r) (by decide : 0 < 4)
  have ht : Tendsto (fun k : ℕ => 4*k+r) atTop atTop :=
    tendsto_atTop_mono (fun k => by change k ≤ 4*k+r; omega) tendsto_id
  filter_upwards [ht.eventually (shifted_eventually_symmetric_of_degree_mod_four hs)]
    with k hk ho hi
  exact ho (Or.inl (hk (by omega) hi))

theorem shifted_parity_subsequence_frequencies {s r : ℕ}
    (hs : 0 < s) (hr : r % 4 = 2 ∨ r % 4 = 3) :
    Tendsto (triple (Means.S (fun k => shiftedExpSection s (4*k+r)))
      (Means.A (fun k => shiftedExpSection s (4*k+r)))
      (Means.O (fun k => shiftedExpSection s (4*k+r))))
      atTop (𝓝 (1,0,0)) :=
  (shifted_parity_subsequence_symmetric_frequency_one hs hr).prodMk_nhds
    ((shifted_parity_subsequence_alternating_frequency_zero hs hr).prodMk_nhds
      (shifted_parity_subsequence_other_frequency_zero hs hr))

end TaylorGalois.Mittag
