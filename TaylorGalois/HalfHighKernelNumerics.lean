import TaylorGalois.HalfHighKernelData
import TaylorGalois.HalfHighKernelRate

/-!
# Exact rates and sizes of the three upper-window kernels

Every assertion here is a finite integer or rational calculation.  In
particular, the rates are checked from the integer coefficient tables,
without using floating-point output from their discovery.
-/

namespace TaylorGalois.Primes.HalfHigh

structure NumericCertificate (A : KernelData) (k : ℕ) : Prop where
  modulus_ok : A.modulus = 3 ∨ A.modulus = 4
  denominator_pos : 0 < A.denominator
  norm_le : kernelNorm A ≤ 100*A.denominator
  chebyshev_pos : ∀ v ∈ A.chebyshev, 0 < v.1
  errors_range : ∀ v ∈ A.errors, 0 < v.1 ∧ v.1 ≤ 15000
  rate_lower : (A.denominator:ℚ)*(k+1)/6000 ≤ coefficientRate A

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem three_numeric : NumericCertificate threeData 110 := by
  refine ⟨by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  norm_num [coefficientRate,positiveRate,negativeRate,envelopeRate,threeData,Int.toNat]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem four_numeric : NumericCertificate fourData 110 := by
  refine ⟨by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  norm_num [coefficientRate,positiveRate,negativeRate,envelopeRate,fourData,Int.toNat]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem total_numeric : NumericCertificate totalData 527 := by
  refine ⟨by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  norm_num [coefficientRate,positiveRate,negativeRate,envelopeRate,totalData,Int.toNat]

end TaylorGalois.Primes.HalfHigh
