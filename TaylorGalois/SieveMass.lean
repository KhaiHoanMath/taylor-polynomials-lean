import TaylorGalois.SieveWeights
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A lower bound for the mass of the prime detector

Separating off a square from each positive integer shows that the
squarefree harmonic sum dominates half the harmonic sum.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace TaylorGalois.Sieve.Weight

private theorem inv_sq_sum {z : ℕ} (hz : 0 < z) :
    (∑ j ∈ Icc 1 z, 1 / (j : ℝ)^2) ≤ 2 - 1 / (z : ℝ) := by
  induction z,hz using Nat.le_induction with
  | base => norm_num
  | succ z hz ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ z + 1), Nat.cast_add, Nat.cast_one]
    refine (add_le_add_left ih _).trans ?_
    have h : 0 < (z : ℝ) := by positivity
    field_simp
    nlinarith

private theorem harmonic_le_mass (z : ℕ) :
    (harmonic z : ℝ) ≤ mass z * 2 := by
  by_cases hz : 0 < z
  · let f (a b : ℕ) : ℝ := (μ a : ℝ)^2 / a * (1 / (b:ℝ)^2)
    let g (n a b : ℕ) : ℝ := if b^2*a = n then f a b else 0
    have hg (n a b : ℕ) : 0 ≤ g n a b := by
      unfold g f
      split <;> positivity
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    calc
      _ ≤ ∑ n ∈ Icc 1 z, ∑ a ∈ Icc 1 z, ∑ b ∈ Icc 1 z, g n a b := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨hn,hnz⟩ := mem_Icc.mp hn
        obtain ⟨a,b,h,ha⟩ := Nat.sq_mul_squarefree n
        have hb : b ≠ 0 := by rintro rfl; simp at h; omega
        have ha' : a ∈ Icc 1 z := mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr ha.ne_zero,
          (Nat.le_of_dvd hn (show a ∣ n by rw [← h]; exact dvd_mul_left _ _)).trans hnz⟩
        have hb' : b ∈ Icc 1 z := mem_Icc.mpr ⟨by omega, (Nat.le_of_dvd hn
          (show b ∣ n by rw [← h,sq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).trans hnz⟩
        refine le_trans ?_ (single_le_sum (f := fun a => ∑ b ∈ Icc 1 z, g n a b)
          (fun a _ => sum_nonneg fun b _ => hg n a b) ha')
        refine le_trans ?_ (single_le_sum (f := g n a) (fun b _ => hg n a b) hb')
        have he : (μ a : ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree ha
        rw [show g n a b = f a b from if_pos h, Rat.cast_inv, Rat.cast_natCast]
        simp [f, he, ← h, mul_comm, one_div]
      _ = ∑ a ∈ Icc 1 z, ∑ b ∈ Icc 1 z, ∑ n ∈ Icc 1 z, g n a b := by
        rw [sum_comm]
        exact sum_congr rfl fun a _ => sum_comm
      _ ≤ ∑ a ∈ Icc 1 z, ∑ b ∈ Icc 1 z, f a b := by
        refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
        simp only [g, sum_ite_eq]
        split
        · exact le_rfl
        · unfold f; positivity
      _ = mass z * (∑ j ∈ Icc 1 z, 1 / (j : ℝ)^2) := by
        simp only [mass, f, sum_mul, mul_sum]
        exact sum_comm
      _ ≤ mass z * 2 := by
        exact mul_le_mul_of_nonneg_left ((inv_sq_sum hz).trans (sub_le_self _ (by positivity)))
          (sum_nonneg fun q _ => by positivity)
  · simp [show z = 0 by omega, harmonic, mass]

theorem mass_lower (k : ℕ) : (k : ℝ) ≤ 4 * mass (2^k) := by
  have h : Real.log ((2:ℝ)^k) ≤ (harmonic (2^k) : ℝ) := by
    refine le_trans ?_ (log_add_one_le_harmonic (2^k))
    apply Real.log_le_log (by positivity)
    push_cast
    linarith
  rw [Real.log_pow] at h
  have hl : (1:ℝ)/2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith [mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg (α := ℝ) k),
    harmonic_le_mass (2^k)]

end TaylorGalois.Sieve.Weight
