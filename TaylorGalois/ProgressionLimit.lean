import Mathlib.NumberTheory.LSeries.PrimesInAP
import TaylorGalois.TauberianPrimeIdeal

/-!
# Prime number theorem in a fixed arithmetic progression

Mathlib supplies a continuous extension of the residue-class L-series
with its pole removed. We combine it with the project's Wiener–Ikehara
theorem and the removal of higher prime powers. The modulus is fixed
throughout this argument.
-/

namespace TaylorGalois.PrimeSupply
open Filter Finset Chebyshev ArithmeticFunction ArithmeticFunction.vonMangoldt
open scoped Topology

variable {q : ℕ} [NeZero q] (a : ZMod q)

theorem progression_limit (ha : IsUnit a) :
    Tendsto (fun N : ℕ ↦ (∑ p ∈ (Nat.primesLE N).filter (fun p : ℕ ↦ (p : ZMod q) = a),
      Real.log p) / (N:ℝ)) atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  have hw : IsWienerIkehara (residueClass a) (Real.log 4 + 4)
      (q.totient : ℝ)⁻¹ (LFunctionResidueClassAux a) := by
    refine ⟨residueClass_nonneg a, ?_, continuousOn_LFunctionResidueClassAux a, ?_⟩
    · intro N
      calc
        _ ≤ ∑ i ∈ range N, ArithmeticFunction.vonMangoldt i :=
          sum_le_sum fun i _ => residueClass_le a i
        _ ≤ psi N := by
          rw [psi_eq_sum_Icc, Nat.floor_natCast]
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
          exact fun i hi => mem_Icc.mpr ⟨Nat.zero_le _, (mem_range.mp hi).le⟩
        _ ≤ _ := psi_le_const_mul_self (Nat.cast_nonneg N)
    · simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using eqOn_LFunctionResidueClassAux ha
  refine (PrimeZeta.tendsto_sum_primes_div hw zero_le_one
    (fun n => by simpa only [one_mul] using residueClass_le a n)).congr fun N => ?_
  rw [sum_filter]
  refine congrArg (· / (N:ℝ)) (sum_congr rfl fun p hp => ?_)
  simp only [residueClass, Set.indicator, Set.mem_ofPred_eq,
    vonMangoldt_apply_prime (Nat.mem_primesLE.mp hp).2]

end TaylorGalois.PrimeSupply
