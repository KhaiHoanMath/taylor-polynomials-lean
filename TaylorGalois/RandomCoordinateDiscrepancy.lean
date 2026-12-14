import TaylorGalois.RandomDiscrepancyFamily

/-!
# A coordinate discrepancy is bounded by the full joint discrepancy

The unused coordinates have modulus one. This is an embedding of actual
congruence events, and does not assume independence between reductions.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

variable {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

def coordinateModulus (i : I) (P : (ZMod (q i))[X]) : ∀ j, (ZMod (q j))[X] :=
  Pi.mulSingle i P

def coordinateRemainder (i : I) (C : (ZMod (q i))[X]) : ∀ j, (ZMod (q j))[X] :=
  Pi.single i C

theorem coordinate_degreeNorm (i : I) (P : (ZMod (q i))[X]) :
    degreeNorm q (fun j => (coordinateModulus q i P j).natDegree) = (q i : ℝ)^P.natDegree := by
  unfold degreeNorm
  rw [prod_eq_single i]
  · simp only [coordinateModulus, Pi.mulSingle_eq_same]
  · intro j _ hj
    simp [coordinateModulus, Pi.mulSingle_eq_of_ne hj]
  · simp

omit [Fintype I] in
theorem coordinate_remainderProbability (p : Fin L → ℝ) (n : ℕ) (i : I)
    (P C : (ZMod (q i))[X]) :
    jointRemainderProbability q p n (coordinateModulus q i P) (coordinateRemainder q i C) =
      jointRemainderProbability (fun _ : Unit => q i) p n (fun _ => P) (fun _ => C) := by
  unfold jointRemainderProbability
  apply sum_congr rfl
  intro a _
  congr 1
  apply propext
  constructor
  · intro h u
    simpa only [coordinateModulus, coordinateRemainder, Pi.mulSingle_eq_same, Pi.single_eq_same] using h i
  · intro h j
    by_cases hji : j = i
    · subst j
      simpa only [coordinateModulus, coordinateRemainder, Pi.mulSingle_eq_same, Pi.single_eq_same] using h ()
    · simp [coordinateModulus, Pi.mulSingle_eq_of_ne hji]

theorem coordinate_modulusDiscrepancy_le (p : Fin L → ℝ) (n : ℕ) (i : I)
    (d : Unit → ℕ) (H : ∀ u, MonicDegree (ZMod (q i)) (d u)) :
    jointModulusDiscrepancy (fun _ : Unit => q i) p n d H ≤
      jointModulusDiscrepancy q p n
        (fun j => (coordinateModulus q i (H ()).val j).natDegree)
        (fun j => ⟨coordinateModulus q i (H ()).val j, by
          by_cases hji : j = i
          · subst j
            simpa only [coordinateModulus, Pi.mulSingle_eq_same] using (H ()).property.1
          · simp [coordinateModulus, Pi.mulSingle_eq_of_ne hji], rfl⟩) := by
  unfold jointModulusDiscrepancy
  apply sup'_le
  intro C _
  let C' : ∀ j, degreeLT (ZMod (q j)) (coordinateModulus q i (H ()).val j).natDegree :=
    fun j => ⟨coordinateRemainder q i (C ()).val j, by
      by_cases hji : j = i
      · subst j
        simpa only [coordinateModulus, coordinateRemainder, Pi.single_eq_same, Pi.mulSingle_eq_same, (H ()).property.2] using
          (C ()).property
      · simp [coordinateRemainder, Pi.single_eq_of_ne hji]⟩
  have hle := le_sup' (fun C : ∀ j, degreeLT (ZMod (q j))
      (coordinateModulus q i (H ()).val j).natDegree =>
        |jointRemainderProbability q p n (coordinateModulus q i (H ()).val)
          (fun j => (C j).val) -
          (degreeNorm q (fun j => (coordinateModulus q i (H ()).val j).natDegree))⁻¹|)
      (mem_univ C')
  apply le_trans _ hle
  apply le_of_eq
  dsimp only [C']
  rw [coordinate_remainderProbability, coordinate_degreeNorm]
  congr 2
  simp only [degreeNorm, Fintype.prod_unique, (H ()).property.2]

omit [Fintype I] in
theorem boundedMonicTuple_val_injective (m : ℕ) :
    Function.Injective (fun H : BoundedMonicTuple q m => fun i => (H.2 i).val) := by
  rintro ⟨d,H⟩ ⟨e,G⟩ h
  have hde : d = e := by
    funext i
    apply Fin.ext
    rw [← (H i).property.2, ← (G i).property.2]
    exact congrArg Polynomial.natDegree (congrFun h i)
  subst e
  congr 1
  funext i
  exact Subtype.ext (congrFun h i)

theorem coordinate_boundedDiscrepancy_le (p : Fin L → ℝ) (n m : ℕ) (i : I) :
    jointBoundedDiscrepancy (fun _ : Unit => q i) p n m ≤
      jointBoundedDiscrepancy q p n m := by
  let : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
  let T := BoundedMonicTuple (fun _ : Unit => q i) m
  let D : T → ∀ j, (ZMod (q j))[X] := fun H => coordinateModulus q i (H.2 ()).val
  have hD (H : T) (j : I) : (D H j).Monic := by
    by_cases hji : j = i
    · subst j
      simpa only [D, coordinateModulus, Pi.mulSingle_eq_same] using (H.2 ()).property.1
    · simp [D, coordinateModulus, Pi.mulSingle_eq_of_ne hji]
  have hd (H : T) (j : I) : (D H j).natDegree ≤ m := by
    by_cases hji : j = i
    · subst j
      simpa only [D, coordinateModulus, Pi.mulSingle_eq_same, (H.2 ()).property.2] using
        (Nat.le_of_lt_succ (H.1 ()).isLt)
    · simp [D, coordinateModulus, Pi.mulSingle_eq_of_ne hji]
  let e : T → BoundedMonicTuple q m := fun H =>
    ⟨fun j => ⟨(D H j).natDegree, Nat.lt_succ_of_le (hd H j)⟩,
      fun j => ⟨D H j, hD H j, rfl⟩⟩
  have he : Function.Injective e := by
    intro H G h
    apply boundedMonicTuple_val_injective (fun _ : Unit => q i) m
    have hh := congrArg (fun F : BoundedMonicTuple q m => (F.2 i).val) h
    funext u
    cases u
    simpa only [e, D, coordinateModulus, Pi.mulSingle_eq_same] using hh
  have hbound (H : T) : boundedTupleDiscrepancy (fun _ : Unit => q i) p n m H ≤
      boundedTupleDiscrepancy q p n m (e H) := by
    by_cases h0 : ∀ u, (H.2 u).val.coeff 0 ≠ 0
    · have h0' : ∀ j, (D H j).coeff 0 ≠ 0 := by
        intro j
        by_cases hji : j = i
        · subst j
          simpa only [D, coordinateModulus, Pi.mulSingle_eq_same] using h0 ()
        · simp [D, coordinateModulus, Pi.mulSingle_eq_of_ne hji]
      simp only [boundedTupleDiscrepancy, if_pos h0, e, if_pos h0']
      exact coordinate_modulusDiscrepancy_le q p n i (fun u => (H.1 u).val) H.2
    · simp only [boundedTupleDiscrepancy, if_neg h0]
      exact boundedTupleDiscrepancy_nonneg q p n m (e H)
  rw [← sum_boundedTupleDiscrepancy (fun _ : Unit => q i),
    ← sum_boundedTupleDiscrepancy q]
  calc
    _ ≤ ∑ H : T, boundedTupleDiscrepancy q p n m (e H) := sum_le_sum (fun H _ => hbound H)
    _ = ∑ H ∈ (univ : Finset T).image e, boundedTupleDiscrepancy q p n m H := by
      rw [sum_image (fun H _ G _ h => he h)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun H _ _ => boundedTupleDiscrepancy_nonneg q p n m H)

end TaylorGalois.RandomPolynomial
