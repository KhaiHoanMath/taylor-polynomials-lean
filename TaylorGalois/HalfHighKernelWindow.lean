import TaylorGalois.HalfHighKernelNumerics
import TaylorGalois.HalfHighKernelLower

/-! # Interpreting quotient-three kernel products as high prime windows -/

namespace TaylorGalois.Primes.HalfHigh
open Nat Finset Bias
open scoped Classical

theorem numeric_product {A : KernelData} {k n : ℕ}
    (hn : 2^80 ≤ n) (hnum : NumericCertificate A k) (hA : ∀ t, A.GoodAt t)
    (s : Bool) : 2^(k*n/1000) < targetProduct A s (6*n) := by
  have he : ∀ v ∈ A.errors, 0 < v.1 := fun v hv => (hnum.errors_range v hv).1
  have hlarge : ∀ v ∈ A.errors, 2^60 ≤ (6*n)/v.1 := by
    intro v hv
    obtain ⟨hpos,hmax⟩ := hnum.errors_range v hv
    rw [Nat.le_div_iff_mul_le hpos]
    have hh := Nat.mul_le_mul_left (2^60) hmax
    omega
  exact target_product_lower hnum.modulus_ok hA (by omega) hnum.norm_le he hlarge
    (exponent_gap (by omega) hnum.denominator_pos hnum.norm_le hnum.chebyshev_pos he
      hnum.rate_lower) s

theorem quotient_three_window {n p : ℕ} (hn : 4 ≤ n) (hp : p.Prime)
    (ht : 6*n/p = 3) : p ∈ window n ∧ 3*n < 2*p := by
  have h₃ : 3 ≤ 6*n/p ↔ 3*p ≤ 6*n := Nat.le_div_iff_mul_le hp.pos
  have h₄ : 4 ≤ 6*n/p ↔ 4*p ≤ 6*n := Nat.le_div_iff_mul_le hp.pos
  have hlow : 3*n < 2*p := by omega
  have hhigh : p ≤ 2*n := by omega
  exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hhigh⟩,hp⟩,hlow⟩

theorem target_subset_high {A : KernelData} {n : ℕ} (hn : 4 ≤ n) (s : Bool) :
    targetPrimes A s (6*n) ⊆ (window n).filter (fun p => 3*n < 2*p) := by
  intro p hp
  obtain ⟨hprime,ht,_⟩ := mem_filter.mp hp
  exact mem_filter.mpr (quotient_three_window hn (Nat.mem_primesLE.mp hprime).2 ht)

theorem chiSign_residue {d p r : ℕ} (hd : d = 3 ∨ d = 4)
    (hr : r = 1 ∨ r = d-1) (h : chiSign d (decide (r=1)) p = 1) : p%d = r := by
  rcases hd with rfl|rfl <;> rcases hr with rfl|rfl <;>
    norm_num [chiSign,chi] at h ⊢ <;> omega

theorem target_subset_residue {A : KernelData} {n r : ℕ} (hn : 4 ≤ n)
    (hd : A.modulus = 3 ∨ A.modulus = 4) (hc : A.classed = true)
    (hr : r = 1 ∨ r = A.modulus-1) :
    targetPrimes A (decide (r=1)) (6*n) ⊆
      (window n).filter (fun p => 3*n < 2*p ∧ p%A.modulus=r) := by
  intro p hp
  obtain ⟨hprime,ht,hchi⟩ := mem_filter.mp hp
  obtain ⟨hw,hh⟩ := quotient_three_window hn (Nat.mem_primesLE.mp hprime).2 ht
  exact mem_filter.mpr ⟨hw,hh,chiSign_residue hd hr (hchi hc)⟩

theorem kernel_high_total {A : KernelData} {k n : ℕ}
    (hn : 2^80 ≤ n) (hnum : NumericCertificate A k) (hA : ∀ t, A.GoodAt t) :
    2^(k*n/1000) < ∏ p ∈ (window n).filter (fun p => 3*n < 2*p),p := by
  exact (numeric_product hn hnum hA true).trans_le
    (prod_le_prod_of_subset_of_one_le' (target_subset_high (by omega) true)
      (fun p hp _ => (mem_filter.mp (mem_filter.mp hp).1).2.pos))

theorem kernel_high_residue {A : KernelData} {k n r : ℕ}
    (hn : 2^80 ≤ n) (hnum : NumericCertificate A k) (hA : ∀ t, A.GoodAt t)
    (hc : A.classed = true) (hr : r = 1 ∨ r = A.modulus-1) :
    2^(k*n/1000) < ∏ p ∈ (window n).filter (fun p => 3*n < 2*p ∧ p%A.modulus=r),p := by
  exact (numeric_product hn hnum hA (decide (r=1))).trans_le
    (prod_le_prod_of_subset_of_one_le'
      (target_subset_residue (by omega) hnum.modulus_ok hc hr)
      (fun p hp _ => (mem_filter.mp (mem_filter.mp hp).1).2.pos))

end TaylorGalois.Primes.HalfHigh
