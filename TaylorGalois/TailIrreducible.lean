import TaylorGalois.TailIrreducibleExpanded
import TaylorGalois.TailReduction
import TaylorGalois.PrescribeReverse

/-!
# The prime-power criterion in §6

The reduced section is the reciprocal of the noncyclotomic part.
Both irreducibility criteria here hold with the *original* length
m = n + 1 − k, even when the cyclotomic part is nontrivial.
-/

noncomputable section
namespace TaylorGalois.Tail
open Polynomial

variable {N n k p e : ℕ}

/-- The two irreducibility tests, in the variable of the Taylor section. -/
theorem reduced_irreducible_of_edges (hN : 0 < N) (hk : 0 < k) (hn : k ≤ n)
    (hc : ∀ p : ℕ, p.Prime → p ∣ N+1 → (n+1-k).Coprime (padicValNat p (N+1)))
    (hs : (∃ p e : ℕ, p.Prime ∧ N+1 = p^e) ∨ k - k.gcd (n+1) < n+1-k) :
    Irreducible (reduced N k n) := by
  let d := k.gcd (n+1)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hk
  have ha : (n+1)/d*d = n+1 := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have hb : k/d*d = k := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have hkd : 0 < k/d := Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_left ..)) hd
  have hlt : k/d < (n+1)/d := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le d)
    omega
  have h₁ : (n+1)/d - 1 + 1 = (n+1)/d := by omega
  have h₂ : ((n+1)/d - 1 + 1 - k/d)*d = n+1-k := by
    rw [h₁,Nat.mul_sub_right_distrib,ha,hb]
  have hcop : (k/d).Coprime ((n+1)/d - 1 + 1) := by
    rw [h₁]
    exact Nat.coprime_div_gcd_div_gcd hd
  apply irreducible_inflated hN hkd (by omega) hcop hd
  · rw [h₂]
    exact hc
  · rw [h₂]
    rcases hs with h|h
    · exact Or.inl h
    · refine Or.inr (Or.inl ?_)
      rw [inflated_degree _ _ (by omega),Nat.mul_sub_right_distrib,ha,one_mul]
      change k-d < n+1-k at h
      omega

theorem reduced_irreducible_prime_power (hk : 0 < k) (hn : k ≤ n)
    (hp : p.Prime) (he : 0 < e) (hM : N+1 = p^e) (hc : (n+1-k).Coprime e) :
    Irreducible (reduced N k n) := by
  have : 1 < p^e := one_lt_pow₀ hp.one_lt he.ne'
  apply reduced_irreducible_of_edges (by omega) hk hn _ (.inl ⟨p,e,hp,hM⟩)
  intro q hq hd
  rw [hM] at hd
  have hqp := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)
  let : Fact p.Prime := ⟨hp⟩
  rw [hqp,hM,padicValNat.pow,padicValNat.self hp.one_lt,mul_one]
  exact hc

theorem reduced_eq_positive (N : ℕ) (hk : 0 < k) (hn : k ≤ n) (hc : k.Coprime (n+1)) :
    reduced N k n = positive N k n := by
  have h := positive_factorization N hk hn
  simpa only [hc.gcd_eq_one,geom,Finset.sum_range_one,pow_zero,one_mul] using h.symm

/-- The exact Taylor-section criterion in the prime-power case. -/
theorem positive_prime_power_iff (hk : 0 < k) (hn : k ≤ n)
    (hp : p.Prime) (he : 0 < e) (hM : N+1 = p^e) (hc : (n+1-k).Coprime e) :
    Irreducible (positive N k n) ↔ k.Coprime (n+1) := by
  refine ⟨fun hi => by_contra fun h => positive_reducible N hk hn h hi,fun h => ?_⟩
  rw [← reduced_eq_positive N hk hn h]
  exact reduced_irreducible_prime_power hk hn hp he hM hc

/-- The exact test for a general terminal coefficient when m > k-d. -/
theorem positive_of_edges_iff (hN : 0 < N) (hk : 0 < k) (hn : k ≤ n)
    (hc : ∀ p : ℕ, p.Prime → p ∣ N+1 → (n+1-k).Coprime (padicValNat p (N+1)))
    (hs : k - k.gcd (n+1) < n+1-k) :
    Irreducible (positive N k n) ↔ k.Coprime (n+1) := by
  refine ⟨fun hi => by_contra fun h => positive_reducible N hk hn h hi,fun h => ?_⟩
  rw [← reduced_eq_positive N hk hn h]
  exact reduced_irreducible_of_edges hN hk hn hc (.inr hs)

end TaylorGalois.Tail
