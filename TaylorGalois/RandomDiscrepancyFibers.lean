import TaylorGalois.RandomDiscrepancyFamily

/-!
# Averaged discrepancy for divisor families with bounded fibers

The bounded-fiber version is needed when a divisor is represented by a
smooth part, a rough part, and a sieve subset in more than one way.
The error is the maximal fiber cardinality times the actual Δ.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

variable {I J : Type*} [Fintype I] [Fintype J] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

theorem sum_divisor_errors_le_discrepancy_of_fibers (p : Fin L → ℝ) (n m C : ℕ)
    (D : J → ∀ i, (ZMod (q i))[X]) (hD : ∀ j i, (D j i).Monic)
    (h0 : ∀ j i, (D j i).coeff 0 ≠ 0) (hd : ∀ j i, (D j i).natDegree ≤ m)
    (hC : ∀ H, ((univ : Finset J).filter (fun j => D j=H)).card ≤ C) :
    (∑ j, |jointRemainderProbability q p n (D j) 0 -
      (degreeNorm q (fun i => (D j i).natDegree))⁻¹|) ≤
      C * jointBoundedDiscrepancy q p n m := by
  let e : J → BoundedMonicTuple q m := fun j =>
    ⟨fun i => ⟨(D j i).natDegree,Nat.lt_succ_of_le (hd j i)⟩,
      fun i => ⟨D j i,hD j i,rfl⟩⟩
  have hsingle (j : J) :
      |jointRemainderProbability q p n (D j) 0 -
        (degreeNorm q (fun i => (D j i).natDegree))⁻¹| ≤
      boundedTupleDiscrepancy q p n m (e j) := by
    simp only [boundedTupleDiscrepancy,e,if_pos (h0 j)]
    unfold jointModulusDiscrepancy
    exact Finset.le_sup' (fun R : ∀ i, degreeLT (ZMod (q i)) (D j i).natDegree =>
      |jointRemainderProbability q p n (D j) (fun i => (R i).val) -
        (degreeNorm q (fun i => (D j i).natDegree))⁻¹|) (mem_univ 0)
  have hc (H : BoundedMonicTuple q m) :
      ((univ : Finset J).filter (fun j => e j=H)).card ≤ C := by
    apply (card_le_card (t := (univ : Finset J).filter
      (fun j => D j = fun i => (H.2 i).val)) ?_).trans (hC _)
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    exact congrArg (fun H : BoundedMonicTuple q m => fun i => (H.2 i).val)
      (mem_filter.mp hj).2
  calc
    _ ≤ ∑ j, boundedTupleDiscrepancy q p n m (e j) := sum_le_sum (fun j _ => hsingle j)
    _ = ∑ H : BoundedMonicTuple q m, ∑ j ∈ (univ : Finset J).filter (fun j => e j=H),
        boundedTupleDiscrepancy q p n m (e j) :=
      (sum_fiberwise_of_maps_to (fun j _ => mem_univ (e j)) _).symm
    _ ≤ ∑ H : BoundedMonicTuple q m, C * boundedTupleDiscrepancy q p n m H := by
      apply sum_le_sum
      intro H _
      calc
        _ = ∑ _j ∈ (univ : Finset J).filter (fun j => e j=H),
            boundedTupleDiscrepancy q p n m H :=
          sum_congr rfl (fun j hj => by rw [(mem_filter.mp hj).2])
        _ = (((univ : Finset J).filter (fun j => e j=H)).card : ℝ) *
            boundedTupleDiscrepancy q p n m H := by simp only [sum_const,nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc H))
          (boundedTupleDiscrepancy_nonneg q p n m H)
    _ = _ := by rw [← mul_sum, sum_boundedTupleDiscrepancy]

end TaylorGalois.RandomPolynomial
