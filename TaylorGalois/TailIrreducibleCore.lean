import TaylorGalois.TailIrreducible

/-!
# The explicit noncyclotomic polynomial in §6

The formulas below identify the reciprocal of the reduced Taylor
section with both presentations of C in the manuscript.
-/

noncomputable section
namespace TaylorGalois.Tail
open Polynomial Prescription

variable {N n k p e d : ℕ}

private theorem reverse_expand (f : ℚ[X]) (hd : 0 < d) :
    (expand ℚ d f).reverse = expand ℚ d f.reverse := by
  ext i
  by_cases hi : i ≤ f.natDegree*d
  · rw [coeff_reverse,natDegree_expand,revAt_le hi]
    by_cases h : d ∣ i
    · obtain ⟨j,rfl⟩ := h
      rw [mul_comm d j] at hi ⊢
      have hj := Nat.le_of_mul_le_mul_right hi hd
      rw [← Nat.sub_mul,coeff_expand_mul hd,coeff_expand_mul hd,coeff_reverse,revAt_le hj]
    · rw [coeff_expand hd,coeff_expand hd,if_neg h,
        if_neg (mt (Nat.dvd_sub_iff_right hi (dvd_mul_left _ _)).mp h)]
  · have hl := (reverse_natDegree_le (expand ℚ d f)).trans_lt
      (show (expand ℚ d f).natDegree < i by rw [natDegree_expand]; omega)
    have hr : (expand ℚ d f.reverse).natDegree < i := by
      rw [natDegree_expand]
      exact (Nat.mul_le_mul_right d (reverse_natDegree_le f)).trans_lt (lt_of_not_ge hi)
    rw [coeff_eq_zero_of_natDegree_lt hl,coeff_eq_zero_of_natDegree_lt hr]

theorem reverse_positive (N : ℕ) (hn : k ≤ n) :
    (positive N k n).reverse = X^(n+1-k) * geom k + C (N+1:ℚ) * geom (n+1-k) := by
  have hdeg : (positive N k n).natDegree = n := section_degree (by positivity) hn
  ext i
  rw [coeff_add,coeff_X_pow_mul',coeff_C_mul,coeff_geom,coeff_geom]
  by_cases hi : i ≤ n
  · rw [coeff_reverse,hdeg,revAt_le hi,positive,sectionPoly,trunc,coeff_segment]
    simp only [coefficients,Nat.zero_add]
    split_ifs <;> first | omega | ring
  · have hle := reverse_natDegree_le (positive N k n)
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    split_ifs <;> first | omega | ring

/-- C in the original trinomial variable. -/
def core (N k n : ℕ) := (reduced N k n).reverse

theorem core_formula (N : ℕ) (hk : 0 < k) (hn : k ≤ n) :
    let m := n+1-k
    let d := k.gcd (n+1)
    core N k n = X^m * expand ℚ d (geom (k/d)) +
      C (N+1:ℚ) * expand ℚ d (geom (m/d)) := by
  let d := k.gcd (n+1)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hk
  have ha : (n+1)/d*d = n+1 := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have hb : k/d*d = k := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have hlt : k/d < (n+1)/d := lt_of_mul_lt_mul_right (by omega) (Nat.zero_le d)
  have hkd : 0 < k/d := Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_left ..)) hd
  have hn' : k/d ≤ (n+1)/d - 1 := by omega
  have hm : ((n+1)/d - 1 + 1 - k/d)*d = n+1-k := by
    rw [show (n+1)/d - 1 + 1 = (n+1)/d by omega,Nat.sub_mul,ha,hb]
  have hm' : (n+1-k)/d = (n+1)/d - 1 + 1 - k/d := by
    exact (congrArg (fun x => x/d) hm.symm).trans (Nat.mul_div_cancel _ hd)
  dsimp only
  rw [core,reduced,reverse_expand _ hd,reverse_positive _ hn',
    map_add,map_mul,map_pow,expand_X,map_mul,expand_C,← pow_mul,mul_comm d,hm,hm']


private theorem expand_geom {i : ℕ} (hi : d ∣ i) :
    expand ℚ d (geom (i/d)) * (X^d-1) = X^i-1 := by
  have h := congrArg (expand ℚ d) (show geom (i/d) * (X-1) = X^(i/d)-1 from geom_sum_mul ..)
  rw [map_mul,map_sub,expand_X,map_one,map_sub,map_pow,expand_X,map_one,← pow_mul,
    Nat.mul_div_cancel' hi] at h
  exact h

theorem core_identity (N : ℕ) (hk : 0 < k) (hn : k ≤ n) :
    core N k n * (X^(k.gcd (n+1))-1) =
      X^(n+1) + C (N:ℚ) * X^(n+1-k) - C (N+1:ℚ) := by
  have ha := Nat.gcd_dvd_right k (n+1)
  have hb := Nat.gcd_dvd_left k (n+1)
  have hm := Nat.dvd_sub ha hb
  rw [core_formula N hk hn,add_mul,mul_assoc,expand_geom hb,mul_assoc (C _),expand_geom hm,
    map_add,map_one]
  have h : (X:ℚ[X])^(n+1-k)*X^k = X^(n+1) := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  linear_combination h

theorem core_irreducible (hk : 0 < k) (hn : k ≤ n) (hi : Irreducible (reduced N k n)) :
    Irreducible (core N k n) := by
  apply Specialization.irreducible_reverse hi
  have h0 : (positive N k n).coeff 0 = 1 := by
    rw [positive,sectionPoly,trunc,coeff_segment]
    simp [coefficients,hk]
  rw [positive_factorization N hk hn,mul_coeff_zero] at h0
  intro h
  simp [h] at h0

/-- Prime-power criterion for the explicit noncyclotomic polynomial. -/
theorem core_prime_power (hk : 0 < k) (hn : k ≤ n)
    (hp : p.Prime) (he : 0 < e) (hM : N+1 = p^e) (hc : (n+1-k).Coprime e) :
    Irreducible (core N k n) :=
  core_irreducible hk hn (reduced_irreducible_prime_power hk hn hp he hM hc)

/-- The general criterion, with no prime-power restriction on M. -/
theorem core_of_edges (hN : 0 < N) (hk : 0 < k) (hn : k ≤ n)
    (hc : ∀ p : ℕ, p.Prime → p ∣ N+1 → (n+1-k).Coprime (padicValNat p (N+1)))
    (hs : k - k.gcd (n+1) < n+1-k) : Irreducible (core N k n) :=
  core_irreducible hk hn (reduced_irreducible_of_edges hN hk hn hc (.inr hs))

end TaylorGalois.Tail
