import TaylorGalois.RandomIntervalDegreeMean
import TaylorGalois.RandomPartitionAdditive

/-! # Many parts in the upper logarithmic window -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.RandomPolynomial
open Finset Filter Polynomial
open scoped BigOperators Classical Topology

/-- Actual factor partitions have many parts between n^(1-α) and n/log n.
The probability exponent is deliberately weakened to keep one simple
bound with an explicit constant and no logarithmic factor. -/
theorem positive_law_fourPrime_large_parts_bound {L : ℕ}
    (q : Fin 4 → ℕ) [∀ i, Fact (q i).Prime]
    (hc : Pairwise fun i j => (q i).Coprime (q j)) (hprod : ∏ i, q i = 210)
    (hL : 2 ≤ L) {p : Fin L → ℝ} (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1)
    (h : Fourier26.FourierTest p) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Fin 4,
      eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => (((factorPartition (monicPolynomial (R := ZMod (q i)) a)).filter
          (fun k => k ≤ logPartCutoff n ∧ partIntervalStart n α ≤ k)).card : ℝ) ≤
            (α/32)*Real.log n) ≤ (3*Real.exp 5)*(n : ℝ)^(-α/32) := by
  filter_upwards [positive_law_fourPrime_partition_additive_bound q hc hprod hL hp hs h,
    eventually_interval_degreeMean_lower hα hα1, eventually_ge_atTop 1]
      with n hbound hmean hn i
  let D := fun k => partIntervalStart n α ≤ k
  have hb := hbound (logPartCutoff n) (logPartCutoff_le n) i D
  have hcover : eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => (((factorPartition (monicPolynomial (R := ZMod (q i)) a)).filter
        (fun k => k ≤ logPartCutoff n ∧ D k)).card : ℝ) ≤ (α/32)*Real.log n) ≤
      eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => (((factorPartition (monicPolynomial (R := ZMod (q i)) a)).filter
          (fun k => k ≤ logPartCutoff n ∧ D k)).card : ℝ) ≤
            selectedDegreeMean (logPartCutoff n) D/16) := by
    apply eventMass_mono (vectorMass_nonneg (fun _ a => (hp a).le))
    intro a ha
    linarith only [ha,hmean]
  apply (hcover.trans (by
    convert hb using 1 <;> congr
    funext a
    congr <;> exact Subsingleton.elim _ _)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ Real.exp ((-α/32)*Real.log n) := Real.exp_le_exp.mpr (by linarith only [hmean])
    _ = _ := by
      rw [Real.rpow_def_of_pos (by exact_mod_cast hn : (0 : ℝ) < n)]
      congr 1
      ring

end TaylorGalois.RandomPolynomial
