import TaylorGalois.RandomFareyMixing
import TaylorGalois.RandomBoundedMixing

/-!
# Weak bounds for the normalized reduced Fourier averages

Counting Farey fractions through their injective coefficient fingerprints
and applying the uniform quotient-character contraction gives the small-
degree estimate needed alongside the four-prime large sieve.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 200000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators PowerSeries Classical

variable {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

/-- The number of joint reduced fractions is at most the square of the denominator norm. -/
theorem card_jointFarey_le (d : I → ℕ) :
    (Fintype.card (∀ i, FareyPair (ZMod (q i)) (d i)) : ℝ) ≤
      degreeNorm q d * degreeNorm q d := by
  rw [Fintype.card_pi,Nat.cast_prod]
  calc
    _ ≤ ∏ i, (q i : ℝ)^(2*d i) := by
      apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
      intro i _
      have hh := card_fareyPair_le (K := ZMod (q i)) (d i)
      simp only [ZMod.card] at hh
      exact_mod_cast hh
    _ = _ := by simp only [two_mul,pow_add,prod_mul_distrib,degreeNorm]

/-- Small-degree normalized reduced averages obey the same scalar contraction. -/
theorem jointUnitFareyAverage_le_of_gap
    (hc : Pairwise fun i j => (q i).Coprime (q j))
    {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    {β : ℝ} (hβ : 0 ≤ β)
    (hgap : ∀ χ : AddChar (ZMod (∏ i, q i)) ℂ, χ ≠ 0 →
      ‖coefficientTransform p (residueLetter (P := ∏ i, q i)) χ‖ ≤ β)
    (d : I → ℕ) (hd0 : d ≠ 0) (D : ℕ) (hd : ∀ i, d i ≤ D) (n : ℕ) :
    jointUnitFareyAverage q p n d ≤ degreeNorm q d * β^(n/D) := by
  have hsum :
      (∑ u ∈ (univ : Finset (∀ i, FareyPair (ZMod (q i)) (d i))).filter
        (fun u => ∀ i, (u i).val.2.coeff 0 ≠ 0),
        seriesFourierWeight q p n
          (fun i => reciprocalSeries (d i) (u i).val.1 (u i).val.2)) ≤
      (degreeNorm q d * degreeNorm q d) * β^(n/D) := by
    calc
      _ ≤ ∑ _u : ∀ i, FareyPair (ZMod (q i)) (d i), β^(n/D) := by
        apply le_trans (sum_le_sum (fun u hu =>
          farey_seriesFourierWeight_le_of_gap q hc hp hs hβ hgap hd0 u
            (mem_filter.mp hu).2 hd n))
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => pow_nonneg hβ _)
      _ ≤ _ := by
        simp only [sum_const,card_univ,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (card_jointFarey_le q d) (pow_nonneg hβ _)
  calc
    _ ≤ (degreeNorm q d)⁻¹ * ((degreeNorm q d * degreeNorm q d) * β^(n/D)) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (degreeNorm_pos q d).le)
    _ = _ := by rw [← mul_assoc,inv_mul_cancel_left₀ (degreeNorm_pos q d).ne']

/-- A convenient upper bound using only the common degree cutoff. -/
theorem jointUnitFareyAverage_le_power_of_gap
    (hc : Pairwise fun i j => (q i).Coprime (q j))
    {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    {β : ℝ} (hβ : 0 ≤ β)
    (hgap : ∀ χ : AddChar (ZMod (∏ i, q i)) ℂ, χ ≠ 0 →
      ‖coefficientTransform p (residueLetter (P := ∏ i, q i)) χ‖ ≤ β)
    (d : I → ℕ) (hd0 : d ≠ 0) (D : ℕ) (hd : ∀ i, d i ≤ D) (n : ℕ) :
    jointUnitFareyAverage q p n d ≤ ((∏ i, q i : ℕ) : ℝ)^D * β^(n/D) :=
  (jointUnitFareyAverage_le_of_gap q hc hp hs hβ hgap d hd0 D hd n).trans
    (mul_le_mul_of_nonneg_right (degreeNorm_le_power q d D hd) (pow_nonneg hβ _))

end TaylorGalois.RandomPolynomial
