import TaylorGalois.RandomDiscrepancyLimit

/-!
# Actual discrepancy errors for an injective family of divisors

The averaged discrepancy controls the sum of errors over any finite family
of distinct monic polynomial moduli with bounded degree and nonzero constants.
The proof embeds the family into the actual degree/modulus indexing set.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 300000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

variable {I J : Type*} [Fintype I] [Fintype J] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

/-- A bounded tuple of monic moduli, with its exact degree vector retained. -/
abbrev BoundedMonicTuple (m : ℕ) :=
  Σ d : I → Fin (m+1), ∀ i, MonicDegree (ZMod (q i)) (d i).val

def boundedTupleDiscrepancy (p : Fin L → ℝ) (n m : ℕ) (H : BoundedMonicTuple q m) : ℝ :=
  if ∀ i, (H.2 i).val.coeff 0 ≠ 0 then
    jointModulusDiscrepancy q p n (fun i => (H.1 i).val) H.2 else 0

theorem boundedTupleDiscrepancy_nonneg (p : Fin L → ℝ) (n m : ℕ)
    (H : BoundedMonicTuple q m) : 0 ≤ boundedTupleDiscrepancy q p n m H := by
  unfold boundedTupleDiscrepancy
  split
  · exact jointModulusDiscrepancy_nonneg q p n _ _
  · exact le_rfl

theorem sum_boundedTupleDiscrepancy (p : Fin L → ℝ) (n m : ℕ) :
    (∑ H : BoundedMonicTuple q m, boundedTupleDiscrepancy q p n m H) =
      jointBoundedDiscrepancy q p n m := by
  rw [Fintype.sum_sigma]
  unfold jointBoundedDiscrepancy jointUnitDegreeDiscrepancy
  apply sum_congr rfl
  intro d _
  rw [sum_filter]
  apply sum_congr rfl
  intro H _
  unfold boundedTupleDiscrepancy
  by_cases hh : ∀ i, (H i).val.coeff 0 ≠ 0
  · simp only [if_pos hh]
  · simp only [if_neg hh]

/-- The genuine summed divisibility errors of a finite family are bounded by Δ.
Distinctness is required only of the polynomial tuples, not their degree vectors. -/
theorem sum_divisor_errors_le_discrepancy (p : Fin L → ℝ) (n m : ℕ)
    (D : J → ∀ i, (ZMod (q i))[X]) (hD : ∀ j i, (D j i).Monic)
    (h0 : ∀ j i, (D j i).coeff 0 ≠ 0) (hd : ∀ j i, (D j i).natDegree ≤ m)
    (hinj : Function.Injective D) :
    (∑ j, |jointRemainderProbability q p n (D j) 0 -
      (degreeNorm q (fun i => (D j i).natDegree))⁻¹|) ≤
      jointBoundedDiscrepancy q p n m := by
  let e : J → BoundedMonicTuple q m := fun j =>
    ⟨fun i => ⟨(D j i).natDegree,Nat.lt_succ_of_le (hd j i)⟩,
      fun i => ⟨D j i,hD j i,rfl⟩⟩
  have he : Function.Injective e := by
    intro j k hjk
    apply hinj
    exact congrArg (fun H : BoundedMonicTuple q m => fun i => (H.2 i).val) hjk
  have hsingle (j : J) :
      |jointRemainderProbability q p n (D j) 0 -
        (degreeNorm q (fun i => (D j i).natDegree))⁻¹| ≤
      boundedTupleDiscrepancy q p n m (e j) := by
    simp only [boundedTupleDiscrepancy,e,if_pos (h0 j)]
    unfold jointModulusDiscrepancy
    exact Finset.le_sup' (fun C : ∀ i, degreeLT (ZMod (q i)) (D j i).natDegree =>
      |jointRemainderProbability q p n (D j) (fun i => (C i).val) -
        (degreeNorm q (fun i => (D j i).natDegree))⁻¹|) (mem_univ 0)
  calc
    _ ≤ ∑ j, boundedTupleDiscrepancy q p n m (e j) := sum_le_sum fun j _ => hsingle j
    _ = ∑ H ∈ univ.image e, boundedTupleDiscrepancy q p n m H := by
      rw [sum_image (fun j _ k _ hjk => he hjk)]
    _ ≤ ∑ H : BoundedMonicTuple q m, boundedTupleDiscrepancy q p n m H :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun H _ _ => boundedTupleDiscrepancy_nonneg q p n m H)
    _ = _ := sum_boundedTupleDiscrepancy q p n m

end TaylorGalois.RandomPolynomial
