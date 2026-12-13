import TaylorGalois.RandomBoundedDiscrepancy
import TaylorGalois.RandomJointMixing

/-!
# An unconditional averaged joint discrepancy bound

For every positive interval law and every finite family of pairwise
coprime prime moduli, one fixed β < 1 controls all polynomial moduli.
Summing the actual residue discrepancies gives

Δ(n;m) ≤ (m+1)^r P^m β^(n/m),

where P is the product of the primes and r their number. This estimate
is useful for small denominator degrees and is independent of FourierTest.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

variable {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

/-- The number of monic tuples of coordinate degree at most D is bounded by P^D. -/
theorem degreeNorm_le_power (d : I → ℕ) (D : ℕ) (hd : ∀ i, d i ≤ D) :
    degreeNorm q d ≤ ((∏ i, q i : ℕ) : ℝ)^D := by
  calc
    _ ≤ ∏ i, (q i : ℝ)^D := by
      apply prod_le_prod (fun _ _ => pow_nonneg (Nat.cast_nonneg _) _)
      intro i _
      exact pow_le_pow_right₀ (by exact_mod_cast (Fact.out : (q i).Prime).one_lt.le) (hd i)
    _ = _ := by rw [prod_pow,Nat.cast_prod]

section Explicit
variable (hc : Pairwise fun i j => (q i).Coprime (q j))
    {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    {β : ℝ} (hβ : 0 ≤ β)
    (hgap : ∀ χ : AddChar (ZMod (∏ i, q i)) ℂ, χ ≠ 0 →
      ‖coefficientTransform p (residueLetter (P := ∏ i, q i)) χ‖ ≤ β)

include hc hp hs hβ hgap

/-- The maximum over every proper residue class obeys the uniform joint mixing bound. -/
theorem jointModulusDiscrepancy_le_of_gap (n : ℕ) (d : I → ℕ)
    (H : ∀ i, MonicDegree (ZMod (q i)) (d i))
    (h0 : ∀ i, (H i).val.coeff 0 ≠ 0) (D : ℕ) (hd : ∀ i, d i ≤ D) :
    jointModulusDiscrepancy q p n d H ≤ β^(n/D) := by
  unfold jointModulusDiscrepancy
  apply sup'_le
  intro C _
  have hh := jointRemainderProbability_discrepancy_le_of_gap q hc hp hs hβ hgap
    (fun i => (H i).val) (fun i => (H i).property.1)
    (fun i => isUnit_iff_ne_zero.mpr (h0 i))
    (fun i => (H i).property.2.trans_le (hd i)) n (fun i => (C i).val)
  have he : (∏ i, (q i : ℝ)^(H i).val.natDegree) = degreeNorm q d :=
    prod_congr rfl (fun i _ => congrArg (fun k => (q i : ℝ)^k) (H i).property.2)
  rw [he] at hh
  exact hh

/-- Actual summed maximum discrepancies for an exact degree vector. -/
theorem jointUnitDegreeDiscrepancy_le_of_gap (n : ℕ) (d : I → ℕ)
    (D : ℕ) (hd : ∀ i, d i ≤ D) :
    jointUnitDegreeDiscrepancy q p n d ≤ degreeNorm q d * β^(n/D) := by
  calc
    _ ≤ ∑ H ∈ (univ : Finset (∀ i, MonicDegree (ZMod (q i)) (d i))).filter
        (fun H => ∀ i, (H i).val.coeff 0 ≠ 0), β^(n/D) := by
      apply sum_le_sum
      intro H hH
      exact jointModulusDiscrepancy_le_of_gap q hc hp hs hβ hgap n d H
        (mem_filter.mp hH).2 D hd
    _ ≤ ∑ _H : ∀ i, MonicDegree (ZMod (q i)) (d i), β^(n/D) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => pow_nonneg hβ _)
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_pi,card_monicDegree,ZMod.card,
        nsmul_eq_mul,Nat.cast_prod,Nat.cast_pow,degreeNorm]

/-- Complete weak averaged estimate, valid for every n and every degree cutoff m. -/
theorem jointBoundedDiscrepancy_le_of_gap (n m : ℕ) :
    jointBoundedDiscrepancy q p n m ≤
      (m+1 : ℝ)^Fintype.card I * ((∏ i, q i : ℕ) : ℝ)^m * β^(n/m) := by
  calc
    _ ≤ ∑ _d : I → Fin (m+1), ((∏ i, q i : ℕ) : ℝ)^m * β^(n/m) := by
      apply sum_le_sum
      intro d _
      exact (jointUnitDegreeDiscrepancy_le_of_gap q hc hp hs hβ hgap n
        (fun i => (d i).val) m (fun i => Nat.le_of_lt_succ (d i).isLt)).trans
        (mul_le_mul_of_nonneg_right (degreeNorm_le_power q (fun i => (d i).val) m
          (fun i => Nat.le_of_lt_succ (d i).isLt)) (pow_nonneg hβ _))
    _ = _ := by simp [mul_assoc]

end Explicit

/-- A strictly positive law gives a uniform unconditional bound for the actual averaged
joint divisor discrepancy, with one constant β independent of n and m. -/
theorem positive_law_joint_bounded_discrepancy_mixing
    (hc : Pairwise fun i j => (q i).Coprime (q j)) (hL : 2 ≤ L) {p : Fin L → ℝ} (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1) :
    ∃ β : ℝ, 0 ≤ β ∧ β < 1 ∧ ∀ n m : ℕ,
      jointBoundedDiscrepancy q p n m ≤
        (m+1 : ℝ)^Fintype.card I * ((∏ i, q i : ℕ) : ℝ)^m * β^(n/m) := by
  let : NeZero (∏ i, q i) := ⟨prod_ne_zero_iff.mpr (fun i _ =>
    (Fact.out : (q i).Prime).ne_zero)⟩
  obtain ⟨β,hβ,hβ1,hgap⟩ := exists_residue_spectral_gap (P := ∏ i, q i) hL hp hs
  exact ⟨β,hβ,hβ1,jointBoundedDiscrepancy_le_of_gap q hc (fun a => (hp a).le) hs hβ hgap⟩

end TaylorGalois.RandomPolynomial
