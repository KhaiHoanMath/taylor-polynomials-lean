import TaylorGalois.HalfHighKernelWindow
import TaylorGalois.HalfHighKernelChecked

/-!
# Quantitative prime products above three quarters of the endpoint

The three finite, kernel-checked factorial kernels prove the exact
prime-product estimates needed for a positive half-integral margin.
-/

namespace TaylorGalois.Primes.HalfHigh
open Nat Finset
open scoped Classical

theorem high_total_product {n : ℕ} (hn : 2^80 ≤ n) :
    2^(527*n/1000) < ∏ p ∈ (window n).filter (fun p => 3*n < 2*p),p :=
  kernel_high_total hn total_numeric total_kernel

theorem high_residue_product {n d r : ℕ} (hn : 2^80 ≤ n)
    (hd : d = 3 ∨ d = 4) (hr : r = 1 ∨ r = d-1) :
    2^(110*n/1000) < ∏ p ∈ (window n).filter (fun p => 3*n < 2*p ∧ p%d=r),p := by
  rcases hd with rfl|rfl
  · exact kernel_high_residue hn three_numeric three_kernel rfl hr
  · exact kernel_high_residue hn four_numeric four_kernel rfl hr

end TaylorGalois.Primes.HalfHigh
