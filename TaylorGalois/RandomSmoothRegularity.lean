import TaylorGalois.RandomSmoothDegreeTail
import TaylorGalois.RandomSmoothDivisorTail

/-! # Actual simultaneous smooth-part regularity at one cutoff -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

variable {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

theorem joint_smooth_irregular_mass {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a)
    (n m ℓ : ℕ) (hℓ : 800 ≤ ℓ) (hlog : 1000 ≤ Real.log ℓ)
    (hmdeg : smoothDegreeCap ℓ+ℓ ≤ m) (hmmul : 2*ℓ*smoothMomentOrder ℓ ≤ m) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => ∃ i,
        smoothDegreeCap ℓ < (factorPart
          (fun P => P ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ)
          (monicPolynomial a)).natDegree ∨
        smoothDivisorCap ℓ < (monicDivisors (factorPart
          (fun P => P ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ)
          (monicPolynomial a))).card) ≤
      Fintype.card I * (smoothDegreeConstant*(ℓ : ℝ)^(-3/5 : ℝ)+
        (400/199 : ℝ)*(ℓ : ℝ)^(-1/40000 : ℝ)+3*jointBoundedDiscrepancy q p n m) := by
  let B : (Fin n → Fin L) → ∀ i, (ZMod (q i))[X] := fun a i =>
    factorPart (fun P => P ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ) (monicPolynomial a)
  let E : I → (Fin n → Fin L) → Prop := fun i a =>
    smoothDegreeCap ℓ < (B a i).natDegree ∨ smoothDivisorCap ℓ < (monicDivisors (B a i)).card
  have hlocal (i : I) : eventMass (vectorMass (fun _ : Fin n => p)) (E i) ≤
      smoothDegreeConstant*(ℓ : ℝ)^(-3/5 : ℝ)+
        (400/199 : ℝ)*(ℓ : ℝ)^(-1/40000 : ℝ)+3*jointBoundedDiscrepancy q p n m := by
    have hd := smooth_part_degree_power_tail q hp n m ℓ hℓ hmdeg i
    have ht := smooth_divisor_count_power_tail q hp n m ℓ hlog hmmul i
    have hcover (a : Fin n → Fin L) (ha : E i a) :
        smoothDegreeCap ℓ ≤ (B a i).natDegree ∨
        (ℓ : ℝ)^(18/25 : ℝ) < ((monicDivisors (B a i)).card : ℝ) := by
      rcases ha with h | h
      · exact Or.inl h.le
      · right
        have hc : (smoothDivisorCap ℓ : ℝ) < ((monicDivisors (B a i)).card : ℝ) := by exact_mod_cast h
        exact (Nat.le_ceil _).trans_lt hc
    have hm := eventMass_mono (w := vectorMass (fun _ : Fin n => p))
      (vectorMass_nonneg (fun _ a => hp a)) hcover
    have ho := eventMass_or_le (vectorMass_nonneg (fun _ a => hp a))
      (fun a : Fin n → Fin L => smoothDegreeCap ℓ ≤ (B a i).natDegree)
      (fun a => (ℓ : ℝ)^(18/25 : ℝ) < ((monicDivisors (B a i)).card : ℝ))
    exact hm.trans (ho.trans (by linarith))
  have hc := eventMass_le_sum_of_cover (vectorMass_nonneg (fun _ a => hp a)) univ
    (fun a : Fin n → Fin L => ∃ i,E i a) E
    (fun a ha => by obtain ⟨i,hi⟩ := ha; exact ⟨i,mem_univ _,hi⟩)
  calc
    _ ≤ ∑ i,eventMass (vectorMass (fun _ : Fin n => p)) (E i) := hc
    _ ≤ ∑ _i : I, (smoothDegreeConstant*(ℓ : ℝ)^(-3/5 : ℝ)+
        (400/199 : ℝ)*(ℓ : ℝ)^(-1/40000 : ℝ)+3*jointBoundedDiscrepancy q p n m) :=
      sum_le_sum (fun i _ => hlocal i)
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul]

end TaylorGalois.RandomPolynomial
