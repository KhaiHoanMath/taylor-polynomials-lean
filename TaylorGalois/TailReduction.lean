import TaylorGalois.TailPrime

/-!
# The noncyclotomic factor for positive sections (§6)

After removing the full geometric sum, the remaining factor is a smaller
section evaluated at a power of X. This makes the prime-coefficient
argument apply even when the two exponents are not coprime.
-/

noncomputable section
namespace TaylorGalois.Tail

open Polynomial

/-- The reciprocal of C_{N,k,n} in the manuscript. -/
def reduced (N k n : ℕ) : ℚ[X] :=
  let d := k.gcd (n+1)
  expand ℚ d (positive N (k/d) ((n+1)/d - 1))

private theorem indices {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    let d := k.gcd (n+1)
    0 < k/d ∧ k/d ≤ (n+1)/d - 1 ∧ (k/d).Coprime ((n+1)/d - 1 + 1) := by
  let d := k.gcd (n+1)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hk
  have hdp : 0 < k/d := Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_left ..)) hd
  have hlt : k/d < (n+1)/d := by
    apply lt_of_not_ge
    intro he
    have := Nat.mul_le_mul_left d he
    rw [Nat.mul_div_cancel' (show d ∣ n+1 from Nat.gcd_dvd_right ..),
      Nat.mul_div_cancel' (show d ∣ k from Nat.gcd_dvd_left ..)] at this
    omega
  change 0 < k/d ∧ k/d ≤ (n+1)/d - 1 ∧ (k/d).Coprime ((n+1)/d - 1 + 1)
  refine ⟨hdp, by omega, ?_⟩
  rw [show (n+1)/d - 1 + 1 = (n+1)/d by omega]
  exact Nat.coprime_div_gcd_div_gcd hd

theorem positive_factorization (N : ℕ) {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    positive N k n = geom (k.gcd (n+1)) * reduced N k n := by
  let d := k.gcd (n+1)
  obtain ⟨hkp, hkn, _⟩ := indices hk hn
  have hd : d ∣ n+1 := Nat.gcd_dvd_right ..
  have hd' : d ∣ k := Nat.gcd_dvd_left ..
  have he : (n+1)/d - 1 + 1 = (n+1)/d := by
    have := Nat.div_pos (Nat.le_of_dvd (show 0 < n+1 by omega) hd)
      (show 0 < d from Nat.gcd_pos_of_pos_left _ hk)
    omega
  have htr := congrArg (expand ℚ d) (trinomial 1 (N+1) hkn)
  simp only [map_mul, map_sub, map_add, map_pow, expand_C, expand_X, map_one] at htr
  rw [he, ← pow_mul, ← pow_mul, Nat.mul_div_cancel' hd, Nat.mul_div_cancel' hd'] at htr
  have hx : (X : ℚ[X]) - 1 ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℚ)
  apply mul_right_cancel₀ hx
  rw [positive, trinomial _ _ hn, mul_comm (geom _), mul_assoc, geom, geom_sum_mul]
  simpa only [map_one, map_sub, map_add, reduced, positive, d] using htr.symm

theorem reduced_root {N k n : ℕ} (hN : 0 < N) (hk : 0 < k) (hn : k ≤ n)
    (z : ℂ) (hz : ((reduced N k n).map (algebraMap ℚ ℂ)).IsRoot z) : ‖z‖ < 1 := by
  obtain ⟨_,hkn,hc⟩ := indices hk hn
  rw [reduced, map_expand, expand_eq_comp_X_pow, IsRoot.def, eval_comp, eval_pow, eval_X] at hz
  have h := positive_root hN hkn hc _ hz
  rw [norm_pow] at h
  exact lt_of_not_ge (fun hge => h.not_ge (one_le_pow₀ hge))

theorem reduced_irreducible {N k n : ℕ} (hN : (N+1).Prime) (hk : 0 < k) (hn : k ≤ n) :
    Irreducible (reduced N k n) := by
  obtain ⟨hkp,hkn,hc⟩ := indices hk hn
  exact positive_expand_irreducible hN hkp hkn hc (Nat.gcd_pos_of_pos_left _ hk)

end TaylorGalois.Tail
