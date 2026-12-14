import TaylorGalois.FactorialShiftPrimeBound
import TaylorGalois.PrimeSupplyAP

/-!
# Eventual additive strengthening of the factorial-block prime supply

For each fixed shift `s`, long blocks eventually have a prime divisor
larger than their length plus `s`. The small-ratio case uses the proved
binomial envelope. The proportional case uses the existing prime-number
theorem in a fixed proportional interval. No numerical prime-gap claim
or unproved stronger Sylvester theorem is assumed.
-/

namespace TaylorGalois.Factorial
open Nat Finset Filter
open scoped Topology

private theorem eventually_prime_above_three_quarters :
    ∀ᶠ N : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ 3*N < 4*p ∧ p ≤ N := by
  obtain ⟨δ,hδ,hS⟩ := PrimeSupply.eventually_primes_product (1 : ZMod 1) isUnit_one
    (t := (3/4 : ℝ)) (u := 1) (by norm_num) (by norm_num)
  filter_upwards [hS,eventually_gt_atTop 0] with N hN hN0
  obtain ⟨S,hmem,hprod⟩ := hN
  have hne : S.Nonempty := by
    by_contra hempty
    have he := Finset.not_nonempty_iff_eq_empty.mp hempty
    rw [he,prod_empty,Real.log_one] at hprod
    have hpos : 0 < δ*(N : ℝ) := mul_pos hδ (by exact_mod_cast hN0)
    linarith
  obtain ⟨p,hpS⟩ := hne
  obtain ⟨hp,hl,hu,_⟩ := hmem p hpS
  refine ⟨p,hp,?_,?_⟩
  · exact_mod_cast (show 3*(N : ℝ) < 4*p by linarith)
  · exact_mod_cast (show (p : ℝ) ≤ N by simpa using hu)

/-- For a fixed additive shift, every sufficiently large endpoint and
every block of length between `4*s+300` and half the endpoint have a
prime divisor exceeding the length plus the shift. -/
theorem eventually_prime_factor_above_shift (s : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 4*s+300 ≤ k → 2*k ≤ N →
      ∃ p : ℕ, p.Prime ∧ k+s < p ∧ p ∣ N.descFactorial k := by
  filter_upwards [eventually_prime_above_three_quarters,eventually_ge_atTop 46656,
    eventually_ge_atTop (s^2),eventually_gt_atTop (4*s)] with N hprime hN hs hs4
  intro k hk hk2
  by_contra! hno
  by_cases hk4 : 4*k ≤ N
  · have hchoose : ∀ p : ℕ, p.Prime → k+s < p → ¬p ∣ N.choose k := by
      intro p hp hpk hpc
      apply hno p hp hpk
      apply hpc.trans
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact dvd_mul_left _ _
    have H := shifted_no_large_prime_endpoint_bound hk hk4 hs hchoose
    omega
  · obtain ⟨p,hp,hpl,hpu⟩ := hprime
    have hpk : k+s < p := by omega
    apply hno p hp hpk
    rw [Nat.descFactorial_eq_prod_range]
    have hi : N-p < k := by omega
    have hd := dvd_prod_of_mem (fun i => N-i) (mem_range.mpr hi)
    simpa only [Nat.sub_sub_self hpu] using hd

end TaylorGalois.Factorial
