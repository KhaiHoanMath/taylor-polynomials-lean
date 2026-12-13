import TaylorGalois.TailPrimeConstantDiscriminant

/-!
# The polynomial discriminant at a prime-power final coefficient

When the change index is prime to `p`, the two terms of Swan's formula
have distinct valuations after `m>e*k`. The root-discriminant exponent
is at most `e*n`; this includes the prime-square final coefficient.
-/

noncomputable section
namespace TaylorGalois.Tail
open Polynomial

theorem positive_prime_power_constant_discr {N k n p e : ℕ}
    (hp : p.Prime) (he : 0 < e) (hM : N+1=p^e)
    (hk : 0 < k) (hn : k ≤ n) (hc : k.Coprime (n+1))
    (hpk : ¬p ∣ k) (hgap : e*k < n+1-k) :
    (positive N k n).reverse.discr ≠ 0 ∧
      padicValRat p (positive N k n).reverse.discr ≤ (e*n : ℕ) := by
  let m := n+1-k
  let : Fact p.Prime := ⟨hp⟩
  have hN : 0 < N := by
    have hh := one_lt_pow₀ hp.one_lt he.ne'
    omega
  have hm : 0 < m := by dsimp [m]; omega
  have hmc : m.Coprime k := by
    dsimp [m]
    rwa [Nat.coprime_sub_self_left (by omega),Nat.coprime_comm]
  have hpM : p ∣ N+1 := hM ▸ dvd_pow_self p he.ne'
  have hNk : ¬p ∣ N := by
    intro hh
    have hd : p ∣ 1 := by simpa using Nat.dvd_sub hpM hh
    exact hp.not_dvd_one hd
  have vN : padicValRat p (N : ℚ) = 0 := by
    rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hNk,Int.ofNat_zero]
  have vk : padicValRat p (k : ℚ) = 0 := by
    rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hpk,Int.ofNat_zero]
  have vp : padicValRat p (-(N+1 : ℚ)) = e := by
    rw [padicValRat.neg]
    have hh : (N+1 : ℚ) = (p : ℚ)^e := by exact_mod_cast hM
    rw [hh,padicValRat.pow,padicValRat.self hp.one_lt,mul_one]
  have hq_nonneg : 0 ≤ padicValRat p ((positive N k n).reverse.eval 1) := by
    rw [reverse_positive_eval_one N hn]
    have hh : (k : ℚ)+(N+1 : ℚ)*(n+1-k : ℕ) = ((k+(N+1)*m : ℕ) : ℚ) := by
      simp [m]
    rw [hh,padicValRat.of_nat]
    positivity
  have hcast : ((m-1 : ℕ) : ℤ)+k=n := by
    exact_mod_cast (show m-1+k=n by dsimp [m]; omega)
  have hez : (0 : ℤ) < e := by exact_mod_cast he
  have hkz : (0 : ℤ) < k := by exact_mod_cast hk
  by_cases hpm : p ∣ m
  · have hpA : ¬p ∣ n+1 := by
      intro hh
      have hkm : k+m=n+1 := by dsimp [m]; omega
      rw [←hkm] at hh
      exact hpk ((Nat.dvd_add_iff_left hpm).mpr hh)
    have vA : padicValRat p (n+1 : ℕ) = 0 := by
      rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hpA,Int.ofNat_zero]
    have vm : (1 : ℤ) ≤ padicValRat p (m : ℕ) := by
      rw [padicValRat.of_nat]
      exact_mod_cast one_le_padicValNat_of_dvd hm.ne' hpm
    have hlt : (k : ℤ)*e < m*padicValRat p (m : ℕ) := by
      have hmk : (e : ℤ)*k < m := by exact_mod_cast hgap
      have hmz : (0 : ℤ) < m := by exact_mod_cast hm
      nlinarith
    have hv := Swan.valuation (p := p) (A := n+1) hm hk hmc
      (by dsimp [m]; omega) (a := (N : ℚ)) (b := (-(N+1 : ℚ)))
      (by positivity) (neg_ne_zero.mpr (by positivity))
      (Q := (positive N k n).reverse)
      (by rw [reverse_positive_degree N hk hn]; omega)
      (reverse_positive_identity N hn) (by
        simpa only [Swan.weight,vA,vk,vN,vp,mul_zero,zero_add,add_zero] using hlt.ne)
    have hh := hv.2
    simp only [Swan.weight,vA,vk,vN,vp,mul_zero,zero_add,add_zero,min_eq_left hlt.le] at hh
    refine ⟨hv.1,?_⟩
    push_cast
    nlinarith
  · have vm : padicValRat p (m : ℕ) = 0 := by
      rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hpm,Int.ofNat_zero]
    have vA : 0 ≤ Swan.weight p (n+1) := by
      unfold Swan.weight
      rw [padicValRat.of_nat]
      positivity
    have hlt : (0 : ℤ) < Swan.weight p (n+1)+k*e := by nlinarith
    have hv := Swan.valuation (p := p) (A := n+1) hm hk hmc
      (by dsimp [m]; omega) (a := (N : ℚ)) (b := (-(N+1 : ℚ)))
      (by positivity) (neg_ne_zero.mpr (by positivity))
      (Q := (positive N k n).reverse)
      (by rw [reverse_positive_degree N hk hn]; omega)
      (reverse_positive_identity N hn) (by
        simpa only [Swan.weight,vk,vm,vN,vp,mul_zero,zero_add,add_zero] using hlt.ne')
    have hh := hv.2
    simp only [Swan.weight,vk,vm,vN,vp,mul_zero,add_zero] at hh
    unfold Swan.weight at hlt
    rw [min_eq_right hlt.le] at hh
    refine ⟨hv.1,?_⟩
    push_cast
    nlinarith

end TaylorGalois.Tail
