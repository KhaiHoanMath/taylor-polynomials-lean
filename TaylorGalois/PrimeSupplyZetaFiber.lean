import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Expanding a norm Dirichlet series into a sum over ideals

We sum the nonnegative real series over norm fibers. The zero ideal
contributes zero because the exponent is strictly negative. This
identifies the real part of the complex series with an unordered
sum over the nonzero integral ideals.
-/

namespace TaylorGalois.PrimeZeta

open Filter Ideal Topology nonZeroDivisors Asymptotics NumberField

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

/-- The coefficient of the norm Dirichlet series. -/
def normCount (n : ℕ) : ℝ := Nat.card {I : Ideal (𝓞 K) // absNorm I = n}

/-- The finite sum counts the nonzero ideals, even though the coefficient
function counts the zero ideal at zero. The calculation is the finite
count used in Mathlib's proof of the Dedekind zeta residue formula. -/
theorem sum_normCount (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, normCount K k =
      (Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ n} : ℝ) := by
  simp only [normCount, ← Nat.cast_sum]
  congr 1
  rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

private theorem norm_hasSum {s : ℝ} (hs : 1 < s)
    (hg : (fun n ↦ ∑ k ∈ Finset.Icc 1 n, normCount K k) =O[atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ)) :
    HasSum (fun n : ℕ => normCount K n * (n : ℝ) ^ (-s))
      (LSeries (fun n => normCount K n) s).re := by
  have hl : LSeriesSummable (fun n => normCount K n) s :=
    LSeriesSummable_of_sum_norm_bigO_and_nonneg hg (fun n => Nat.cast_nonneg _) zero_le_one hs
  refine (Complex.hasSum_re (Summable.hasSum hl)).congr_fun fun n => ?_
  rw [LSeries.term_of_ne_zero' (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hs).ne'),
    ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_div,
    Complex.ofReal_re, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]

theorem ideal_hasSum_of_growth {s : ℝ} (hs : 1 < s)
    (hg : (fun n ↦ ∑ k ∈ Finset.Icc 1 n, normCount K k) =O[atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ)) :
    HasSum (fun I : (Ideal (𝓞 K))⁰ => (absNorm I.val : ℝ) ^ (-s))
      (LSeries (fun n => normCount K n) s).re := by
  let f : Ideal (𝓞 K) → ℝ := fun I => (absNorm I : ℝ) ^ (-s)
  have hsupp : Function.support f ⊆ ((Ideal (𝓞 K))⁰ : Set (Ideal (𝓞 K))) := by
    intro I hI
    rw [SetLike.mem_coe, mem_nonZeroDivisors_iff_ne_zero]
    intro he
    apply hI
    simp only [f, he, Submodule.zero_eq_bot, absNorm_bot, Nat.cast_zero,
      Real.zero_rpow (neg_ne_zero.mpr (zero_lt_one.trans hs).ne')]
  apply (hasSum_subtype_iff_of_support_subset hsupp).mpr
  let e := Equiv.sigmaFiberEquiv (fun I : Ideal (𝓞 K) => absNorm I)
  have hnorm := norm_hasSum K hs hg
  have hfib (n : ℕ) : HasSum (fun I : {I : Ideal (𝓞 K) // absNorm I = n} =>
      (f ∘ e) ⟨n, I⟩) (normCount K n * (n : ℝ) ^ (-s)) := by
    let β := {I : Ideal (𝓞 K) // absNorm I = n}
    have : Finite β := (finite_setOfPred_absNorm_eq (S := 𝓞 K) n).to_subtype
    have hsm : Summable (fun _ : β => (n : ℝ) ^ (-s)) := Summable.of_finite
    have hsum := hsm.hasSum
    rw [tsum_const, nsmul_eq_mul] at hsum
    refine hsum.congr_fun fun I => ?_
    change (absNorm I.val : ℝ) ^ (-s) = _
    rw [I.property]
  refine e.hasSum_iff.mp (hnorm.sigma_of_hasSum hfib ?_)
  apply (summable_sigma_of_nonneg (fun x => ?_)).mpr
  · exact ⟨fun n => (hfib n).summable, hnorm.summable.congr fun n => (hfib n).tsum_eq.symm⟩
  · exact Real.rpow_nonneg (Nat.cast_nonneg _) _

end
end TaylorGalois.PrimeZeta
