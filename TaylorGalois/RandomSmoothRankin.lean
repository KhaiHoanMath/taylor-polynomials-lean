import TaylorGalois.RandomSmoothRankinWeights
import TaylorGalois.RandomSmoothDegreeWitness
import TaylorGalois.RandomDivisorUnion
import TaylorGalois.RandomUnitPrimeEuler

/-! # Actual smooth-part degree probability bound -/
noncomputable section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 200000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

variable {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

/-- An unconditional finite probability bound. The real parameter r may be
chosen to optimize the displayed finite Euler product. -/
theorem smooth_part_degree_rankin {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a)
    (n m ℓ u : ℕ) (hm : u+ℓ ≤ m) (i : I) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hq : (q i : ℝ)⁻¹ ≤ r) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => u ≤ (factorPart
        (fun P => P ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ)
        (monicPolynomial a)).natDegree) ≤
      ((q i : ℝ)⁻¹/r)^u /
        (∏ P ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ, (1-r^P.natDegree)) +
      jointBoundedDiscrepancy q p n m := by
  let F := ZMod (q i)
  let S := unitPrimePolynomialsUpTo F ℓ
  let A := SmoothHighMonic F S (u+ℓ) u
  let D : A → F[X] := fun B => B.val.val.2.val
  have hD (B : A) : (D B).Monic := B.val.val.2.property.1
  have h0 (B : A) : (D B).coeff 0 ≠ 0 := by
    change B.val.val.2.val.coeff 0 ≠ 0
    rw [← B.val.property]
    exact factorPart_const_ne_zero _ _ (fun P hP _ =>
      ((mem_unitPrimePolynomialsUpTo F ℓ P).mp hP).2.2.2)
  have hd (B : A) : (D B).natDegree ≤ m :=
    (B.val.val.2.property.2.le.trans (Nat.le_of_lt_succ B.val.val.1.isLt)).trans hm
  have hi : Function.Injective D := by
    intro B C h
    apply Subtype.ext
    apply Subtype.ext
    exact boundedMonic_val_injective F (u+ℓ) h
  have hcover (a : Fin n → Fin L)
      (ha : u ≤ (factorPart (fun P => P ∈ S) (monicPolynomial (R := F) a)).natDegree) :
      ∃ B : A, D B ∣ monicPolynomial a := by
    obtain ⟨G,hG,hGd,hGS,hGlo,hGhi⟩ := factorPart_degree_witness
      (fun P => P ∈ S) (monicPolynomial_monic a) ℓ u
      (fun P hP _ => ((mem_unitPrimePolynomialsUpTo F ℓ P).mp hP).2.1) ha
    let B : A := ⟨⟨⟨⟨G.natDegree,Nat.lt_succ_of_le hGhi⟩,⟨G,hG,rfl⟩⟩,hGS⟩,hGlo⟩
    exact ⟨B,hGd⟩
  have hmass := eventMass_mono (w := vectorMass (fun _ : Fin n => p))
    (vectorMass_nonneg (fun _ a => hp a)) hcover
  have hu := coordinate_divisor_union_mass_le q hp n m i D hD h0 hd hi
  have hs : (∑ B : A, (q i : ℝ)⁻¹^(D B).natDegree) ≤
      ((q i : ℝ)⁻¹/r)^u / (∏ P ∈ S, (1-r^P.natDegree)) :=
    sum_smoothHighMonic_weight_le F S
      (fun P hP => let hh := (mem_unitPrimePolynomialsUpTo F ℓ P).mp hP
        ⟨hh.1,hh.2.2.1⟩) (u+ℓ) u (a := (q i : ℝ)⁻¹) (r := r) (by positivity) hr hr1 hq
  exact hmass.trans (hu.trans (add_le_add hs le_rfl))

end TaylorGalois.RandomPolynomial
