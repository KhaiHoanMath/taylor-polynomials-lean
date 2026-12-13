import TaylorGalois.TailPrimeConstantDiscriminant

/-!
# Discriminant bound when the prime constant divides the index twice

When `p = N+1` is prime and `p^2` divides `k`, the two valuations in
Swan's formula are again distinct. Coprimality makes both the total
degree and the long segment prime to `p`. This complements the earlier
prime-to-`p` index theorem. The exact-valuation-one case is not asserted.
-/

noncomputable section
namespace TaylorGalois.Tail
open Polynomial

theorem positive_prime_square_index_discr {N k n : ℕ}
    (hp : (N+1).Prime) (hk : 0 < k) (hn : k ≤ n)
    (hc : k.Coprime (n+1)) (hpk : (N+1)^2 ∣ k) :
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
  have hpk' : p ∣ k := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hpk
  have hpA : ¬ p ∣ n+1 := by
    intro h
    have hd := Nat.dvd_gcd hpk' h
    rw [hc.gcd_eq_one] at hd
    exact hp.not_dvd_one hd
  have hpm : ¬ p ∣ m := by
    intro h
    have hd := Nat.dvd_gcd h hpk'
    rw [hmc.gcd_eq_one] at hd
    exact hp.not_dvd_one hd
  have hNp : ¬ p ∣ N := by
    intro h
    have ht : p ∣ 1 := by
      have := Nat.dvd_sub (dvd_refl p) h
      simpa [p] using this
    exact hp.not_dvd_one ht
  have vN : padicValRat p (N : ℚ) = 0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hNp, Int.ofNat_zero]
  have vA : padicValRat p (n+1 : ℕ) = 0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hpA, Int.ofNat_zero]
  have vm : padicValRat p (m : ℕ) = 0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hpm, Int.ofNat_zero]
  have vk : (2 : ℤ) ≤ padicValRat p (k : ℚ) := by
    rw [padicValRat.of_nat]
    exact_mod_cast (padicValNat_dvd_iff_le hk.ne').mp hpk
  have vp : padicValRat p (-(N+1 : ℚ)) = 1 := by
    rw [padicValRat.neg]
    simpa only [p, Nat.cast_add, Nat.cast_one] using padicValRat.self hp.one_lt
  have hq_nonneg : 0 ≤ padicValRat p ((positive N k n).reverse.eval 1) := by
    rw [reverse_positive_eval_one N hn]
    have he : (k : ℚ) + (N+1 : ℚ)*(n+1-k : ℕ) = ((k+p*m : ℕ) : ℚ) := by
      simp [p, m]
    rw [he, padicValRat.of_nat]
    positivity
  have hlt : (k : ℤ) < k * padicValRat p (k : ℕ) := by
    have hkz : (0 : ℤ) < k := by exact_mod_cast hk
    nlinarith
  have hv := Swan.valuation (p := p) (A := n+1) hm hk hmc
    (by dsimp [m]; omega) (a := (N : ℚ)) (b := (-(N+1 : ℚ)))
    (by positivity) (neg_ne_zero.mpr (by positivity))
    (Q := (positive N k n).reverse)
    (by rw [reverse_positive_degree N hk hn]; omega)
    (reverse_positive_identity N hn) (by
      simpa only [Swan.weight, vA, vm, vN, vp, mul_zero, mul_one,
        zero_add, add_zero] using hlt.ne)
  have he := hv.2
  simp only [Swan.weight, vA, vm, vN, vp, mul_zero, mul_one,
    zero_add, add_zero, min_eq_left hlt.le] at he
  have hcast : ((m-1 : ℕ) : ℤ) + k = n := by
    exact_mod_cast (show m-1+k=n by dsimp [m]; omega)
  refine ⟨hv.1, ?_⟩
  change padicValRat p (positive N k n).reverse.discr ≤ n
  omega

end TaylorGalois.Tail
