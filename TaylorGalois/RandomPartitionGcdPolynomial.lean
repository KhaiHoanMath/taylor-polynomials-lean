import TaylorGalois.RandomPartitionPairs
import TaylorGalois.RandomPartitionGcdEvents
import TaylorGalois.RandomDiscrepancyLimit

/-!
# Large-gcd collisions in the actual modular factor partition

Both the pair-part bound and the finite union estimate are applied to
the actual sampled integer coefficient vector. No distributional claim
about random partitions is an input hypothesis.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.RandomPolynomial
open Finset
open scoped BigOperators Classical

variable {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

theorem polynomial_large_gcd_mass_le {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a)
    (n m : ℕ) (i : I) {R N : ℕ} (hR : 0 < R) (hN : 2*N ≤ m) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => ∃ k l : ℕ, 1 ≤ k ∧ k ≤ N ∧ 1 ≤ l ∧ l ≤ N ∧
        R < k.gcd l ∧ ({k,l} : Multiset ℕ) ≤
          factorPartition (monicPolynomial (R := ZMod (q i)) a)) ≤
      (1 + Real.log N)^2 / R + (N : ℝ)^2 * jointBoundedDiscrepancy q p n m := by
  have h := partition_large_gcd_mass_le_log (N := N)
    (vectorMass_nonneg (fun _ a => hp a))
    (fun a : Fin n → Fin L => factorPartition (monicPolynomial (R := ZMod (q i)) a))
    hR (by norm_num : (0 : ℝ) ≤ 1) (jointBoundedDiscrepancy_nonneg q p n m)
    (fun k l hk hkN hl hlN => polynomial_pair_parts_mass_le q hp n m i hk hl (by omega))
  simpa only [one_mul] using h

end TaylorGalois.RandomPolynomial
