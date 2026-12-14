import TaylorGalois.FactorialResidueFinite
import TaylorGalois.HalfHighKernelBounds

/-!
# Explicit class-one primes in an upper proportional window

The finite prime certificates and the proved high-window factorial
kernels join at `2^80`. Both classes needed below are therefore supplied
at every integer `N ≥ 3000`, with no asymptotic or prime-supply hypothesis.
-/

namespace TaylorGalois.Factorial
open Nat Finset
open scoped Classical

/-- For modulus three or four, a prime in the class one exists in
`(3N/2,2N]` for every `N ≥ 3000`. -/
theorem prime_one_mod_upper_window {N d : ℕ} (hN : 3000 ≤ N)
    (hd : d=3 ∨ d=4) :
    ∃ p : ℕ, p.Prime ∧ 3*N < 2*p ∧ p ≤ 2*N ∧ p%d=1 := by
  by_cases hlarge : 2^80 ≤ N
  · let S := (Primes.window N).filter (fun p => 3*N < 2*p ∧ p%d=1)
    have hprod : 2^(110*N/1000) < ∏ p ∈ S, p :=
      Primes.HalfHigh.high_residue_product hlarge hd (Or.inl rfl)
    have hne : S ≠ ∅ := by
      intro he
      rw [he, prod_empty] at hprod
      have hpos : 0 < (2 : ℕ)^(110*N/1000) := pow_pos (by decide) _
      omega
    obtain ⟨p, hpS⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨hpwin, hlo, hmod⟩ := mem_filter.mp hpS
    obtain ⟨hpI, hp⟩ := mem_filter.mp hpwin
    exact ⟨p, hp, hlo, (mem_Ioc.mp hpI).2, hmod⟩
  · exact prime_one_mod_finite hN (by omega) hd

/-- The same explicit prime, rescaled for sections of degree `n`, lies
above `n/2` and below `2*(floor(n/3)+1)`. -/
theorem shifted_residue_prime_window {n B d : ℕ} (hn : 9000 ≤ n)
    (hBn : 2*B ≤ n) (hd : d=3 ∨ d=4) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ n < 2*p ∧ p+3 ≤ n ∧
      p ≤ 2*(n/3+1) ∧ p%d=1 := by
  obtain ⟨p, hp, hlo, hhi, hmod⟩ :=
    prime_one_mod_upper_window (N := n/3+1) (by omega) hd
  exact ⟨p, hp, by omega, by omega, by omega, hhi, hmod⟩

end TaylorGalois.Factorial
