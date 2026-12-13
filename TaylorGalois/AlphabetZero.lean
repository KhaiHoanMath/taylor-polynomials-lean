import TaylorGalois.AlphabetTail

/-!
# Computable continuation with vanishing other frequency

The procedure uses a rational law, exact finite conditional probabilities
and the verified Galois order test. The bound on probabilities enters
the correctness proof only.
-/

namespace TaylorGalois.Alphabet
open Finset Filter Topology MeasureTheory Frequency

variable {L : ℕ} [NeZero L] (q : Fin L → ℚ) (a : Block L)

def greedyStep (b : Block L) : Block L := child b (minimize q b (horizon b.1))

def path : ℕ → Block L
  | 0 => a
  | m+1 => greedyStep q (path m)

theorem path_length (m : ℕ) : (path q a m).1 = a.1 + m := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg Nat.succ ih

theorem path_agree {m n : ℕ} (h : m ≤ n) : read (path q a n) ∈ cyl (path q a m) := by
  induction n,h using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ n h ih =>
    have hmem := (cyl_child (path q a n) (minimize q _ (horizon (path q a n).1))
      (read (path q a (n+1)))).mp (fun _ => rfl)
    apply (cyl_iff _ _).mpr
    intro i hi
    exact ((cyl_iff _ _).mp hmem.1 i (by rw [path_length] at hi ⊢; omega)).trans
      ((cyl_iff _ _).mp ih i hi)

def greedy : Word L := fun i => read (path q a (i+1)) i

theorem greedy_mem (m : ℕ) : greedy q a ∈ cyl (path q a m) := by
  apply (cyl_iff _ _).mpr
  intro i hi
  rcases le_total m (i+1) with h|h
  · exact (cyl_iff _ _).mp (path_agree q a h) i hi
  · exact ((cyl_iff _ _).mp (path_agree q a h) i (by rw [path_length]; omega)).symm

noncomputable def potential (b : Block L) := (truncated q b (horizon b.1) : ℝ)

variable (hp : ∀ i, 0 < (q i : ℝ)) (hs : ∑ i, (q i : ℝ) = 1)
include hp hs

theorem potential_bounded (h : PowerBound (law q)) :
    ∃ B : ℝ, ∀ n, potential q (path q a n) ≤ B := by
  obtain ⟨d,hd,hD⟩ := moment_exists (law q) h
  let D := ∑' j, moment (law q) d j
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun j => (q j : ℝ)) univ_nonempty
  let δ := (q i : ℝ)
  have hδ : 0 < δ := hp i
  have hmin (j) : δ ≤ (q j : ℝ) := hi j (mem_univ j)
  have hD' : 0 ≤ D := tsum_nonneg (moment_nonneg _ _)
  have H := (summable_nat_add_iff a.1).mpr (summable_error hd hδ hD')
  refine ⟨potential q a + ∑' m, error d δ D (m+a.1), fun n => ?_⟩
  refine le_trans ?_ (add_le_add_right
    (H.sum_le_tsum (range n) (fun j _ => by unfold error; positivity)) _)
  induction n with
  | zero => simp [path]
  | succ n ih =>
    let b := path q a n
    have hstep : potential q (greedyStep q b) ≤ potential q b + error d δ D b.1 :=
      le_trans (horizon_cost q hp hs hδ hmin hd hD (greedyStep q b) rfl)
        (add_le_add_left (minimize_le q hp hs b (horizon b.1)) _)
    rw [sum_range_succ,← add_assoc,add_comm n a.1,← path_length q a n]
    exact hstep.trans (add_le_add_left ih _)


theorem fixed_cost_le {b : Block L} {w : Word L} (hw : w ∈ cyl b) {n : ℕ} (hn : n ≤ b.1) :
    (∑ j ∈ range n, digit (Means.O (row ℚ w) ∩ Set.Ici 3) j / ((j:ℝ)+1)) ≤
      potential q b := by
  classical
  rw [potential,truncated_eq q hp hs,le_div_iff₀ (mass_pos q hp hs _),sum_mul]
  refine le_trans (b := partialCost q b n) (sum_le_sum ?_)
    (sum_le_sum_of_subset_of_nonneg (range_mono (hn.trans (horizon_ge _)))
      (fun _ _ _ => by unfold weight; positivity))
  intro j hj
  have hj' := mem_range.mp hj
  by_cases he : w ∈ event L j
  · have hsub : cyl b ⊆ event L j := by
      intro v hv
      refine (event_agree (w := w) (v := v) ?_).mp he
      exact fun i hi => ((cyl_iff _ _).mp hw i (by omega)).trans
        ((cyl_iff _ _).mp hv i (by omega)).symm
    rw [digit,if_pos (show j+1 ∈ Means.O (row ℚ w) ∩ Set.Ici 3 from he),
      Set.inter_eq_left.mpr hsub]
    exact le_rfl
  · rw [digit,if_neg (show j+1 ∉ Means.O (row ℚ w) ∩ Set.Ici 3 from he),
      zero_div,zero_mul]
    unfold weight
    positivity

theorem greedy_zero (h : PowerBound (law q)) :
    Tendsto (rate ℚ (greedy q a)) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := potential_bounded q a hp hs h
  apply mean_zero_of_summable
  refine summable_of_sum_range_le (c := B) (fun i => ?_) (fun n => ?_)
  · unfold digit
    split <;> positivity
  · exact le_trans (fixed_cost_le q hp hs (greedy_mem q a n)
      (by rw [path_length]; omega)) (hB n)

omit hp hs

theorem chances_estimate (hL : 26 ≤ L) (h : FourPrimeEstimate L) :
    (∀ i : Fin L, 0 < (chances i : ℝ)) ∧ (∑ i : Fin L, (chances i : ℝ)) = 1 ∧
    PowerBound (law (chances (L := L))) := by
  have hp' (i : Fin L) : 0 < (chances i : ℝ) := by
    rw [chances_cast]
    exact Fourier26.spread_pos hL i.isLt
  have hs' : (∑ i : Fin L, (chances i : ℝ)) = 1 := by
    simp_rw [chances_cast]
    rw [← Finset.sum_range (f := Fourier26.spread L)]
    exact Fourier26.spread_sum hL
  refine ⟨hp',hs',power_of_monic hp' hs' (h _ hp' hs' ?_)⟩
  intro q r hqr hq l
  have ht := Fourier26.spread_four_prime hL hqr hq l
  unfold Fourier26.spectrum at ht
  simp only [Finset.sum_range] at ht
  simpa only [Finset.sum_range,chances_cast] using ht

/-- This algorithm needs no values for the exponent or constant in
the random-polynomial estimate. -/
def zeroWord (b : Block L) : Word L := greedy chances b

/-- Proposition 2.13 for every prescribed finite prefix. -/
theorem proposition_2_13 (hL : 26 ≤ L) (h : FourPrimeEstimate L) (b : Block L)
    (F : Type*) [Field F] [NumberField F] :
    (∀ i < b.1, zeroWord b i = read b i) ∧ Tendsto (rate F (zeroWord b)) atTop (𝓝 0) := by
  obtain ⟨hp',hs',h'⟩ := chances_estimate hL h
  exact ⟨(cyl_iff _ _).mp (greedy_mem chances b 0),
    (zero_iff F _).mp (greedy_zero chances b hp' hs' h')⟩

end TaylorGalois.Alphabet
