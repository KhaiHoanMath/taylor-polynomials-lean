import TaylorGalois.RandomDivisorSieve
import TaylorGalois.RandomRationalFactorEvents

/-!
# Finite divisor unions with one averaged-discrepancy error

Distinct divisor tuples are summed before invoking the averaged
discrepancy. Thus the error is one Δ, rather than the number of divisors
times Δ. The sample uses the same coefficient vector in all coordinates.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

variable {I J : Type*} [Fintype I] [Fintype J] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

theorem divisor_union_mass_le {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a) (n m : ℕ)
    (D : J → ∀ i, (ZMod (q i))[X]) (hD : ∀ j i, (D j i).Monic)
    (h0 : ∀ j i, (D j i).coeff 0 ≠ 0) (hd : ∀ j i, (D j i).natDegree ≤ m)
    (hinj : Function.Injective D) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => ∃ j, ∀ i, D j i ∣ monicPolynomial a) ≤
      (∑ j, (degreeNorm q (fun i => (D j i).natDegree))⁻¹) +
        jointBoundedDiscrepancy q p n m := by
  have hc := eventMass_le_sum_of_cover
    (vectorMass_nonneg (fun _ a => hp a)) (univ : Finset J)
    (fun a : Fin n → Fin L => ∃ j, ∀ i, D j i ∣ monicPolynomial a)
    (fun j a => ∀ i, D j i ∣ monicPolynomial a)
    (fun a ha => by obtain ⟨j,hj⟩ := ha; exact ⟨j,mem_univ _,hj⟩)
  have he := sum_divisor_errors_le_discrepancy q p n m D hD h0 hd hinj
  calc
    _ ≤ ∑ j, eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => ∀ i, D j i ∣ monicPolynomial a) := hc
    _ = ∑ j, jointRemainderProbability q p n (D j) 0 :=
      sum_congr rfl (fun j _ => (jointRemainderProbability_zero_eq_eventMass q p n (D j)).symm)
    _ ≤ ∑ j, ((degreeNorm q (fun i => (D j i).natDegree))⁻¹ +
        |jointRemainderProbability q p n (D j) 0 -
          (degreeNorm q (fun i => (D j i).natDegree))⁻¹|) := by
      apply sum_le_sum
      intro j _
      have h := le_abs_self (jointRemainderProbability q p n (D j) 0 -
        (degreeNorm q (fun i => (D j i).natDegree))⁻¹)
      linarith
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add le_rfl he

/-- The same bound for one coordinate, with the error still controlled by
the actual joint discrepancy over the original family of primes. -/
theorem coordinate_divisor_union_mass_le {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a)
    (n m : ℕ) (i : I) (D : J → (ZMod (q i))[X])
    (hD : ∀ j, (D j).Monic) (h0 : ∀ j, (D j).coeff 0 ≠ 0)
    (hd : ∀ j, (D j).natDegree ≤ m) (hinj : Function.Injective D) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => ∃ j, D j ∣ monicPolynomial a) ≤
      (∑ j, (q i : ℝ)⁻¹^(D j).natDegree) + jointBoundedDiscrepancy q p n m := by
  let G : J → ∀ i, (ZMod (q i))[X] := fun j => Pi.mulSingle i (D j)
  have hG (j : J) (k : I) : (G j k).Monic := by
    by_cases h : k=i
    · subst k; simpa only [G, Pi.mulSingle_eq_same] using hD j
    · simp [G, Pi.mulSingle_eq_of_ne h]
  have hG0 (j : J) (k : I) : (G j k).coeff 0 ≠ 0 := by
    by_cases h : k=i
    · subst k; simpa only [G, Pi.mulSingle_eq_same] using h0 j
    · simp [G, Pi.mulSingle_eq_of_ne h]
  have hGd (j : J) (k : I) : (G j k).natDegree ≤ m := by
    by_cases h : k=i
    · subst k; simpa only [G, Pi.mulSingle_eq_same] using hd j
    · simp [G, Pi.mulSingle_eq_of_ne h]
  have hGi : Function.Injective G := by
    intro j k h
    apply hinj
    simpa only [G, Pi.mulSingle_eq_same] using congrFun h i
  have hnorm (j : J) : (degreeNorm q (fun k => (G j k).natDegree))⁻¹ =
      (q i : ℝ)⁻¹^(D j).natDegree := by
    unfold degreeNorm
    rw [prod_eq_single i]
    · simp only [G, Pi.mulSingle_eq_same, inv_pow]
    · intro k _ hk
      simp [G, Pi.mulSingle_eq_of_ne hk]
    · simp
  have he (a : Fin n → Fin L) : (∃ j, D j ∣ monicPolynomial a) ↔
      ∃ j, ∀ k, G j k ∣ monicPolynomial a := by
    constructor
    · rintro ⟨j,hj⟩
      refine ⟨j,fun k => ?_⟩
      by_cases h : k=i
      · subst k; simpa only [G, Pi.mulSingle_eq_same] using hj
      · simp [G, Pi.mulSingle_eq_of_ne h]
    · rintro ⟨j,hj⟩
      exact ⟨j,by simpa only [G, Pi.mulSingle_eq_same] using hj i⟩
  have hh := divisor_union_mass_le q hp n m G hG hG0 hGd hGi
  have hmass : eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => ∃ j, D j ∣ monicPolynomial a) =
      eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => ∃ j, ∀ k, G j k ∣ monicPolynomial a) := by
    congr 1
    funext a
    exact propext (he a)
  rw [hmass]
  simpa only [hnorm] using hh

end TaylorGalois.RandomPolynomial
