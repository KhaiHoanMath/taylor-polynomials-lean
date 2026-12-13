import TaylorGalois.RandomDivisorNumerators
import TaylorGalois.RandomReducedFractionsNonzero
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Actual averaged polynomial congruence discrepancy

The discrepancy is the maximum over all proper remainder representatives,
then summed over all monic moduli of specified degrees. Fourier inversion,
the character/numerator bijection, and gcd regrouping give its bound by
normalized reduced-denominator averages. No equidistribution assertion is
assumed in this passage from probability to Farey fractions.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 20000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators PowerSeries Classical

variable {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

/-- The cardinality of the product of the polynomial residue rings. -/
def degreeNorm (d : I → ℕ) : ℝ := ∏ i, (q i : ℝ)^(d i)

theorem degreeNorm_pos (d : I → ℕ) : 0 < degreeNorm q d := by
  apply prod_pos
  intro i _
  exact pow_pos (Nat.cast_pos.mpr (Fact.out : (q i).Prime).pos) _

/-- Maximum discrepancy over every proper remainder class for a fixed tuple of moduli. -/
def jointModulusDiscrepancy (p : Fin L → ℝ) (n : ℕ) (d : I → ℕ)
    (H : ∀ i, MonicDegree (ZMod (q i)) (d i)) : ℝ :=
  univ.sup' univ_nonempty (fun C : ∀ i, degreeLT (ZMod (q i)) (d i) =>
    |jointRemainderProbability q p n (fun i => (H i).val) (fun i => (C i).val) -
      (degreeNorm q d)⁻¹|)

/-- Summed maximum discrepancies for an exact degree vector. -/
def jointDegreeDiscrepancy (p : Fin L → ℝ) (n : ℕ) (d : I → ℕ) : ℝ :=
  ∑ H : ∀ i, MonicDegree (ZMod (q i)) (d i), jointModulusDiscrepancy q p n d H

/-- The normalized Fourier average over reduced fractions of an exact degree vector. -/
def jointFareyAverage (p : Fin L → ℝ) (n : ℕ) (d : I → ℕ) : ℝ :=
  (degreeNorm q d)⁻¹ * ∑ u : ∀ i, FareyPair (ZMod (q i)) (d i),
    seriesFourierWeight q p n
      (fun i => reciprocalSeries (d i) (u i).val.1 (u i).val.2)

theorem jointFareyAverage_nonneg (p : Fin L → ℝ) (n : ℕ) (d : I → ℕ) :
    0 ≤ jointFareyAverage q p n d :=
  mul_nonneg (inv_nonneg.mpr (degreeNorm_pos q d).le)
    (sum_nonneg fun _ _ => seriesFourierWeight_nonneg q p n _)

/-- The maximum over residue classes satisfies the proper-numerator Fourier bound. -/
theorem jointModulusDiscrepancy_le_numerator {p : Fin L → ℝ} (hs : ∑ a, p a = 1)
    (n : ℕ) (d : I → ℕ) (H : ∀ i, MonicDegree (ZMod (q i)) (d i)) :
    jointModulusDiscrepancy q p n d H ≤ (degreeNorm q d)⁻¹ *
      ∑ G ∈ (univ : Finset (∀ i, degreeLT (ZMod (q i)) (d i))).erase 0,
        seriesFourierWeight q p n (fun i => reciprocalSeries (d i) (G i).val (H i).val) := by
  unfold jointModulusDiscrepancy
  apply sup'_le
  intro C _
  let (i : I) : Fintype (AdjoinRoot (H i).val) :=
    Module.fintypeOfFintype (AdjoinRoot.powerBasis' (H i).property.1).basis
  exact jointRemainderProbability_reciprocal_discrepancy_of_degree q
    (fun i => (H i).val) (fun i => (H i).property.1) d (fun i => (H i).property.2)
    hs n (fun i => (C i).val)

/-- Fourier inversion and gcd regrouping bound the actual degree-wise averaged discrepancy. -/
theorem jointDegreeDiscrepancy_le_farey {p : Fin L → ℝ} (hs : ∑ a, p a = 1)
    (n : ℕ) (d : I → ℕ) :
    jointDegreeDiscrepancy q p n d ≤
      ∑ ℓ ∈ (univ : Finset (∀ i, Fin (d i+1))).erase 0,
        jointFareyAverage q p n (fun i => (ℓ i).val) := by
  calc
    _ ≤ (degreeNorm q d)⁻¹ *
        ∑ H : ∀ i, MonicDegree (ZMod (q i)) (d i),
          ∑ G ∈ (univ : Finset (∀ i, degreeLT (ZMod (q i)) (d i))).erase 0,
            seriesFourierWeight q p n
              (fun i => reciprocalSeries (d i) (G i).val (H i).val) := by
      rw [mul_sum]
      exact sum_le_sum fun H _ => jointModulusDiscrepancy_le_numerator q hs n d H
    _ = (degreeNorm q d)⁻¹ *
        ∑ ℓ ∈ (univ : Finset (∀ i, Fin (d i+1))).erase 0,
          (∏ i, (q i : ℝ)^(d i-(ℓ i).val)) *
            ∑ u : ∀ i, FareyPair (ZMod (q i)) (ℓ i).val,
              seriesFourierWeight q p n
                (fun i => reciprocalSeries (ℓ i).val (u i).val.1 (u i).val.2) := by
      congr 1
      convert sum_joint_nonzero_reciprocalSeries_by_reduced_degree
        (K := fun i => ZMod (q i)) d (seriesFourierWeight q p n) using 1
      · apply sum_congr rfl
        intro H _
        exact sum_congr (by ext; simp) (fun _ _ => rfl)
      · apply sum_congr (by ext; simp)
        intro ℓ _
        congr 1
        apply prod_congr rfl
        intro i _
        rw [ZMod.card]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro ℓ _
      unfold jointFareyAverage
      have he : degreeNorm q d =
          (∏ i, (q i : ℝ)^(d i-(ℓ i).val)) * degreeNorm q (fun i => (ℓ i).val) := by
        unfold degreeNorm
        rw [← prod_mul_distrib]
        apply prod_congr rfl
        intro i _
        rw [← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (ℓ i).isLt)]
      have hg : 0 < ∏ i, (q i : ℝ)^(d i-(ℓ i).val) := by
        apply prod_pos
        intro i _
        exact pow_pos (Nat.cast_pos.mpr (Fact.out : (q i).Prime).pos) _
      rw [he,mul_inv_rev,← mul_assoc,inv_mul_cancel_right₀ hg.ne']

end TaylorGalois.RandomPolynomial
