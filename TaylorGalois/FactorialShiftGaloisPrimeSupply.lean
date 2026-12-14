import TaylorGalois.PrimeSupplyAP

/-!
# Prime windows for the shifted-exponential Galois argument

For a fixed shift, primes in two fixed proportional intervals eventually
satisfy every numerical condition of the prime-cycle and long-cycle
constructions.  The supply comes from the proved prime number theorem;
the numerical consequences retain all additive shift terms.
-/

namespace TaylorGalois.Mittag
open Filter Finset
open scoped Topology

/-- The numerical hypotheses used by the two actual inertia cycles. -/
structure ShiftedGaloisPrimeWindows (s n q p : ℕ) : Prop where
  q_prime : q.Prime
  q_above_shift : s < q
  q_lower : 2*q ≤ n+s
  q_upper : n+s < 3*q
  q_square : n+s < q^2
  q_fixed : q+3 ≤ n
  q_third : n < 3*q
  p_prime : p.Prime
  p_above_shift : s < p
  p_lower : p ≤ n+s
  p_upper : n+s < 2*p
  p_square : n+s < p^2
  long_half : n < 2*(p-s)
  long_proper : p-s < n
  long_nontrivial : 2 ≤ p-s

private theorem eventually_prime_in_band {t u : ℝ} (ht : 0 < t) (htu : t < u) :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ,
      p.Prime ∧ t*n < p ∧ (p : ℝ) ≤ u*n := by
  obtain ⟨δ,hδ,hS⟩ := PrimeSupply.eventually_primes_product
    (1 : ZMod 1) isUnit_one ht htu
  filter_upwards [hS,eventually_gt_atTop 0] with n hn hn0
  obtain ⟨S,hmem,hprod⟩ := hn
  have hne : S.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he,prod_empty,Real.log_one] at hprod
    have hpos : 0 < δ*(n : ℝ) := mul_pos hδ (by exact_mod_cast hn0)
    linarith
  obtain ⟨p,hp⟩ := hne
  exact ⟨p,(hmem p hp).1,(hmem p hp).2.1,(hmem p hp).2.2.1⟩

/-- The fixed proportional intervals `(2n/5,9n/20]` and `(3n/4,7n/8]`
supply both cycles for every sufficiently large degree at a fixed shift. -/
theorem eventually_shifted_galois_prime_windows (s : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ q p : ℕ, ShiftedGaloisPrimeWindows s n q p := by
  have hq := eventually_prime_in_band (t := (2/5 : ℝ)) (u := 9/20)
    (by norm_num) (by norm_num)
  have hp := eventually_prime_in_band (t := (3/4 : ℝ)) (u := 7/8)
    (by norm_num) (by norm_num)
  filter_upwards [hq,hp,eventually_ge_atTop (100*(s+1))] with n hq hp hn
  obtain ⟨q,hq,hql,hqu⟩ := hq
  obtain ⟨p,hp,hpl,hpu⟩ := hp
  have hql' : 2*n < 5*q := by
    exact_mod_cast (show (2 : ℝ)*n < 5*q by linarith)
  have hqu' : 20*q ≤ 9*n := by
    exact_mod_cast (show (20 : ℝ)*q ≤ 9*n by linarith)
  have hpl' : 3*n < 4*p := by
    exact_mod_cast (show (3 : ℝ)*n < 4*p by linarith)
  have hpu' : 8*p ≤ 7*n := by
    exact_mod_cast (show (8 : ℝ)*p ≤ 7*n by linarith)
  refine ⟨q,p,{
    q_prime := hq
    q_above_shift := by omega
    q_lower := by omega
    q_upper := by omega
    q_square := ?_
    q_fixed := by omega
    q_third := by omega
    p_prime := hp
    p_above_shift := by omega
    p_lower := by omega
    p_upper := by omega
    p_square := ?_
    long_half := by omega
    long_proper := by omega
    long_nontrivial := by omega }⟩
  · have h3 : 3 ≤ q := by omega
    have hh := Nat.mul_le_mul_left q h3
    nlinarith
  · have h2 : 2 ≤ p := hp.two_le
    have hh := Nat.mul_le_mul_left p h2
    nlinarith

end TaylorGalois.Mittag
