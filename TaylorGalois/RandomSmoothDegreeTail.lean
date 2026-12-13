import TaylorGalois.RandomSmoothRankin
import TaylorGalois.RandomSmoothDegreeParameters

/-! # Polynomial decay for an excessive smooth-part degree -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

variable {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

theorem smooth_part_degree_power_tail {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a)
    (n m ℓ : ℕ) (hℓ : 800 ≤ ℓ) (hm : smoothDegreeCap ℓ+ℓ ≤ m) (i : I) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => smoothDegreeCap ℓ ≤ (factorPart
        (fun P => P ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ)
        (monicPolynomial a)).natDegree) ≤
      smoothDegreeConstant*(ℓ : ℝ)^(-3/5 : ℝ)+jointBoundedDiscrepancy q p n m := by
  have hq : 2 ≤ q i := (Fact.out : (q i).Prime).two_le
  obtain ⟨hr,hr',hqr,_,_⟩ := smoothTilt_bounds (q i) ℓ hq hℓ
  have hr1 : smoothTilt (q i) ℓ < 1 := by linarith
  have ht := smooth_part_degree_rankin q hp n m ℓ (smoothDegreeCap ℓ) hm i hr hr1 hqr
  have hx : (0 : ℝ) < ℓ := by exact_mod_cast (Nat.zero_lt_of_lt hℓ)
  have hf := smoothTilt_rankin_factor (q i) ℓ hq hℓ
  have he : (∏ P ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ,
      (1-(smoothTilt (q i) ℓ)^P.natDegree))⁻¹ ≤ smoothDegreeConstant*ℓ := by
    simpa only [ZMod.card] using smoothTilt_inverse_euler_bound (ZMod (q i)) ℓ hℓ
  have hmain : ((q i : ℝ)⁻¹/smoothTilt (q i) ℓ)^smoothDegreeCap ℓ /
      (∏ P ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ,
        (1-(smoothTilt (q i) ℓ)^P.natDegree)) ≤ smoothDegreeConstant*(ℓ : ℝ)^(-3/5 : ℝ) := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ (ℓ : ℝ)^(-8/5 : ℝ)*(smoothDegreeConstant*ℓ) := mul_le_mul hf he
        (inv_nonneg.mpr (prod_nonneg (fun P _ => sub_nonneg.mpr
          (pow_le_one₀ hr.le hr1.le)))) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = smoothDegreeConstant*((ℓ : ℝ)^(-8/5 : ℝ)*(ℓ : ℝ)^(1 : ℝ)) := by
        rw [Real.rpow_one]; ring
      _ = smoothDegreeConstant*(ℓ : ℝ)^((-8/5 : ℝ)+1) := by rw [← Real.rpow_add hx]
      _ = _ := by norm_num
  exact ht.trans (add_le_add hmain le_rfl)

end TaylorGalois.RandomPolynomial
