import TaylorGalois.RandomAdditiveConcentration
import TaylorGalois.RandomFactorPartition

/-!
# The selected additive lower tail for the actual factor partition

The endpoint is stated using the same multiplicity-retaining factorPartition
that is lifted to a Galois permutation by the full Frobenius-merging theorem.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical Topology

theorem selectedFactorCount_eq_partition {p : ℕ} [Fact p.Prime]
    (f : (ZMod p)[X]) (m : ℕ) (D : ℕ → Prop) :
    selectedFactorCount f m D =
      ((factorPartition f).filter (fun d => d ≤ m ∧ D d)).card := by
  rw [factorPartition, Multiset.filter_map, Multiset.card_map]
  unfold selectedFactorCount
  congr
  exact Subsingleton.elim _ _

/-- The actual prime-field factor partitions satisfy BSK's selected
additive lower-tail condition, with t=κ=1/16 and C=3 exp(5), for a common
law-dependent onset. In particular no squarefreeness is assumed. -/
theorem positive_law_fourPrime_partition_additive_bound {L : ℕ}
    (q : Fin 4 → ℕ) [∀ i, Fact (q i).Prime]
    (hc : Pairwise fun i j => (q i).Coprime (q j)) (hprod : ∏ i, q i = 210)
    (hL : 2 ≤ L) {p : Fin L → ℝ} (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1)
    (h : Fourier26.FourierTest p) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) / Real.log n →
      ∀ (i : Fin 4) (D : ℕ → Prop),
        eventMass (vectorMass (fun _ : Fin n => p))
          (fun a => (((factorPartition (monicPolynomial (R := ZMod (q i)) a)).filter
            (fun d => d ≤ m ∧ D d)).card : ℝ) ≤ selectedDegreeMean m D / 16) ≤
          (3 * Real.exp 5) * Real.exp (-selectedDegreeMean m D / 16) := by
  simpa only [selectedFactorCount_eq_partition] using
    positive_law_fourPrime_selected_additive_bound q hc hprod hL hp hs h

end TaylorGalois.RandomPolynomial
