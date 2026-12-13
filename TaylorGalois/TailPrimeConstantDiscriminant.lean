import TaylorGalois.TailPositiveDiscriminant

/-!
# Discriminant at a prime constant term

For a positive Taylor section with prime final coefficient `N+1`,
Swan's formula bounds the discriminant exponent by the degree when
the change index is prime to `N+1` and the final segment is longer
than that index. Both cases, including wild ramification of the
long factor, are treated by the two distinct valuations in Swan's
formula.
-/

noncomputable section
namespace TaylorGalois.Tail
open Polynomial

theorem positive_prime_constant_discr {N k n : ℕ}
    (hp : (N+1).Prime) (hk : 0 < k) (hn : k ≤ n)
    (hc : k.Coprime (n+1)) (hpk : ¬ (N+1) ∣ k)
    (hgap : k < n+1-k) :
    (positive N k n).reverse.discr ≠ 0 ∧
      padicValRat (N+1) (positive N k n).reverse.discr ≤ n := by
  let p := N+1
  let m := n+1-k
  let : Fact p.Prime := ⟨hp⟩
  have hN : 0 < N := by have := hp.two_le; omega
  have hm : 0 < m := by dsimp [m]; omega
  have hmc : m.Coprime k := by
    dsimp [m]
    rwa [Nat.coprime_sub_self_left (by omega), Nat.coprime_comm]
  have hNk : ¬ p ∣ N := by
    intro h
    have ht : p ∣ 1 := by
      have := Nat.dvd_sub (dvd_refl p) h
      simpa [p] using this
    exact hp.not_dvd_one ht
  have vN : padicValRat p (N : ℚ) = 0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hNk, Int.ofNat_zero]
  have vk : padicValRat p (k : ℚ) = 0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hpk, Int.ofNat_zero]
  have vp : padicValRat p (-(N+1 : ℚ)) = 1 := by
    rw [padicValRat.neg]
    simpa only [p, Nat.cast_add, Nat.cast_one] using padicValRat.self hp.one_lt
  have hq_nonneg : 0 ≤ padicValRat p ((positive N k n).reverse.eval 1) := by
    rw [reverse_positive_eval_one N hn]
    have he : (k : ℚ) + (N+1 : ℚ)*(n+1-k : ℕ) = ((k+p*m : ℕ) : ℚ) := by
      simp [p, m]
    rw [he, padicValRat.of_nat]
    positivity
  have hcast : ((m-1 : ℕ) : ℤ) + k = n := by
    exact_mod_cast (show m-1+k=n by dsimp [m]; omega)
  by_cases hpm : p ∣ m
  · have hpA : ¬ p ∣ n+1 := by
      intro h
      have hkm : k+m=n+1 := by dsimp [m]; omega
      rw [← hkm] at h
      exact hpk ((Nat.dvd_add_iff_left hpm).mpr h)
    have vA : padicValRat p (n+1 : ℕ) = 0 := by
      rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hpA, Int.ofNat_zero]
    have vm : (1 : ℤ) ≤ padicValRat p (m : ℕ) := by
      rw [padicValRat.of_nat]
      exact_mod_cast one_le_padicValNat_of_dvd hm.ne' hpm
    have hlt : (k : ℤ) < m * padicValRat p (m : ℕ) := by
      have hmk : (k : ℤ) < m := by exact_mod_cast hgap
      have hmz : (0 : ℤ) < m := by exact_mod_cast hm
      nlinarith
    have hv := Swan.valuation (p := p) (A := n+1) hm hk hmc
      (by dsimp [m]; omega) (a := (N : ℚ)) (b := (-(N+1 : ℚ)))
      (by positivity) (neg_ne_zero.mpr (by positivity))
      (Q := (positive N k n).reverse)
      (by rw [reverse_positive_degree N hk hn]; omega)
      (reverse_positive_identity N hn) (by
        simpa only [Swan.weight, vA, vk, vN, vp, mul_zero, mul_one,
          zero_add, add_zero] using hlt.ne)
    have he := hv.2
    simp only [Swan.weight, vA, vk, vN, vp, mul_zero, mul_one,
      zero_add, add_zero, min_eq_left hlt.le] at he
    refine ⟨hv.1, ?_⟩
    change padicValRat p (positive N k n).reverse.discr ≤ n
    omega
  · have vm : padicValRat p (m : ℕ) = 0 := by
      rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hpm, Int.ofNat_zero]
    have vA : 0 ≤ Swan.weight p (n+1) := by
      unfold Swan.weight
      rw [padicValRat.of_nat]
      positivity
    have hlt : (0 : ℤ) < Swan.weight p (n+1) + k := by
      have hkz : (0 : ℤ) < k := by exact_mod_cast hk
      omega
    have hv := Swan.valuation (p := p) (A := n+1) hm hk hmc
      (by dsimp [m]; omega) (a := (N : ℚ)) (b := (-(N+1 : ℚ)))
      (by positivity) (neg_ne_zero.mpr (by positivity))
      (Q := (positive N k n).reverse)
      (by rw [reverse_positive_degree N hk hn]; omega)
      (reverse_positive_identity N hn) (by
        simpa only [Swan.weight, vk, vm, vN, vp, mul_zero, mul_one,
          zero_add, add_zero] using hlt.ne')
    have he := hv.2
    simp only [Swan.weight, vk, vm, vN, vp, mul_zero, mul_one,
      add_zero] at he
    unfold Swan.weight at hlt
    rw [min_eq_right hlt.le] at he
    refine ⟨hv.1, ?_⟩
    change padicValRat p (positive N k n).reverse.discr ≤ n
    omega

end TaylorGalois.Tail
