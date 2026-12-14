import TaylorGalois.FactorialShiftPrimeBound
import TaylorGalois.FactorialNagura
import TaylorGalois.FactorialShiftedLargePartNumerics

/-!
# Quantitative reduction for the shifted large-prime threshold

The binomial envelope remains effective when the large prime powers
divide a multiplier bounded by the endpoint. This is the quantitative
reduction for the sharp shift-one bounded-coefficient criterion.
-/

namespace TaylorGalois.Factorial.ShiftedLargePart
open Nat Finset SylvesterSchur
open scoped BigOperators

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

theorem choose_dvd_mul_primePowerEnvelope {N k A : ℕ} (hk : k ≤ N)
    (hlarge : ∀ p r, p.Prime → k+1 < p → p^r ∣ N.choose k → p^r ∣ A) :
    N.choose k ∣ A*primePowerEnvelope N (k+1) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p r hp hpr
  by_cases hpk : p ≤ k+1
  · have hr : r ≤ Nat.log p N :=
      ((hp.pow_dvd_iff_le_factorization (Nat.choose_pos hk).ne').mp hpr).trans
        Nat.factorization_choose_le_log
    have hd : p^(Nat.log p N) ∣ primePowerEnvelope N (k+1) := by
      unfold primePowerEnvelope
      exact dvd_prod_of_mem (fun q => q^Nat.log q N)
        (by simp only [primesLe,mem_filter,mem_range]; exact ⟨by omega,hp⟩)
    exact ((pow_dvd_pow p hr).trans hd).trans (dvd_mul_left _ _)
  · exact (hlarge p r hp (by omega) hpr).trans (dvd_mul_right _ _)

theorem choose_le_mul_primePowerEnvelope {N k A : ℕ} (hk : k ≤ N) (hA : 0 < A)
    (hlarge : ∀ p r, p.Prime → k+1 < p → p^r ∣ N.choose k → p^r ∣ A) :
    N.choose k ≤ A*primePowerEnvelope N (k+1) := by
  apply Nat.le_of_dvd _ (choose_dvd_mul_primePowerEnvelope hk hlarge)
  apply Nat.mul_pos hA
  unfold primePowerEnvelope
  exact prod_pos fun p hp => pow_pos (mem_filter.mp hp).2.pos _

theorem choose_le_mul_n_pow_primeCounting {N k A : ℕ} (hN : 0 < N) (hk : k ≤ N)
    (hA : 0 < A)
    (hlarge : ∀ p r, p.Prime → k+1 < p → p^r ∣ N.choose k → p^r ∣ A) :
    N.choose k ≤ A*N^(Nat.primeCounting (k+1)) := by
  refine (choose_le_mul_primePowerEnvelope hk hA hlarge).trans (Nat.mul_le_mul_left A ?_)
  have he : primePowerEnvelope N (k+1) ≤ ∏ p ∈ primesLe (k+1), N := by
    unfold primePowerEnvelope
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ => Nat.pow_log_le_self p hN.ne')
  simpa only [prod_const,card_primesLe_eq_primeCounting] using he

theorem small_large_part_power_bound {N k A : ℕ} (hN : 0 < N) (hk : k ≤ N)
    (hA : 0 < A) (hAN : A ≤ N) (hpi : Nat.primeCounting (k+1)+1 ≤ k)
    (hlarge : ∀ p r, p.Prime → k+1 < p → p^r ∣ N.choose k → p^r ∣ A) :
    N^(k-(Nat.primeCounting (k+1)+1)) ≤ k^k := by
  have hlo := pow_le_choose_mul_pow hk
  have hhi := choose_le_mul_n_pow_primeCounting hN hk hA hlarge
  have hhi' : N.choose k ≤ N^(Nat.primeCounting (k+1)+1) := by
    exact hhi.trans (by simpa [pow_succ,mul_comm] using
      (Nat.mul_le_mul_right (N^Nat.primeCounting (k+1)) hAN))
  have hcomb : N^k ≤ k^k*N^(Nat.primeCounting (k+1)+1) :=
    hlo.trans (by simpa [mul_comm] using Nat.mul_le_mul_right (k^k) hhi')
  have hsplit : N^(k-(Nat.primeCounting (k+1)+1))*N^(Nat.primeCounting (k+1)+1) ≤
      k^k*N^(Nat.primeCounting (k+1)+1) := by
    rwa [←pow_add,Nat.sub_add_cancel hpi]
  exact Nat.le_of_mul_le_mul_right hsplit (pow_pos hN _)

private theorem primeCounting_add_one_lt_third {k : ℕ} (hk : 300 ≤ k) :
    3*(Nat.primeCounting (k+1)+1) < k := by
  let q := (k-29)/30
  have hpi : Nat.primeCounting (k+1) ≤ 10+8*(q+1) := by
    have htmp := Nat.primeCounting'_add_le (a := 30) (k := 31)
      (by decide) (by decide) (k-29)
    have hp31 : Nat.primeCounting' 31=10 := by decide
    have hphi : Nat.totient 30=8 := by decide
    have he : 31+(k-29)=k+2 := by omega
    simpa [he,hp31,hphi,q,Nat.primeCounting,Nat.add_assoc] using htmp
  have hq : 30*q ≤ k-29 := Nat.mul_div_le _ _
  omega

theorem small_large_part_cube {N k A : ℕ} (hk : 300 ≤ k) (hkN : k ≤ N)
    (hA : 0 < A) (hAN : A ≤ N)
    (hlarge : ∀ p r, p.Prime → k+1 < p → p^r ∣ N.choose k → p^r ∣ A) :
    N^2 < k^3 := by
  have hpi := primeCounting_add_one_lt_third hk
  have hc := small_large_part_power_bound (by omega : 0 < N) hkN hA hAN (by omega) hlarge
  apply sq_lt_cube_of_pow_mul_lt
  have hcube : N^(3*(k-(Nat.primeCounting (k+1)+1))) ≤ k^(3*k) := by
    simpa [pow_mul,mul_comm] using Nat.pow_le_pow_left hc 3
  exact (Nat.pow_lt_pow_right (by omega : 1 < N)
    (show 2*k < 3*(k-(Nat.primeCounting (k+1)+1)) by omega)).trans_le hcube

private theorem cubic_polynomial_le_two_pow {q : ℕ} (hq : 100 ≤ q) :
    8*(3*q+2)^3 ≤ 2^q := by
  have hb : 8*(3*100+2)^3 ≤ (2 : ℕ)^100 := by decide
  have hstep : ∀ n, 100 ≤ n → 8*(3*n+2)^3 ≤ 2^n →
      8*(3*(n+1)+2)^3 ≤ 2^(n+1) := by
    intro n hn hi
    have hs : 8*(3*(n+1)+2)^3 ≤ 2*(8*(3*n+2)^3) := by
      nlinarith [Nat.mul_le_mul_right (n^2) hn,Nat.mul_le_mul_right n hn]
    exact hs.trans (by simpa [pow_succ,mul_comm] using Nat.mul_le_mul_left 2 hi)
  exact Nat.le_induction hb hstep q hq

private theorem eight_mul_cube_le_two_pow_div_three {k : ℕ} (hk : 300 ≤ k) :
    8*k^3 ≤ 2^(k/3) := by
  have hle : k ≤ 3*(k/3)+2 := by omega
  exact (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hle 3)).trans
    (cubic_polynomial_le_two_pow (by omega))

theorem not_small_large_part_of_large_block {N k A : ℕ}
    (hk : 300 ≤ k) (h4 : 4*k ≤ N) (hA : 0 < A) (hAN : A ≤ N)
    (hlarge : ∀ p r, p.Prime → k+1 < p → p^r ∣ N.choose k → p^r ∣ A) : False := by
  have hkN : k ≤ N := by omega
  have hN : 0 < N := by omega
  have hcube := small_large_part_cube hk hkN hA hAN hlarge
  have hsq : Nat.sqrt N < k := by
    by_contra! hh
    have hk2 : k^2 ≤ N := by simpa [pow_two] using Nat.le_sqrt.mp hh
    have hk4 : k^4 ≤ N^2 := by simpa [←pow_mul] using Nat.pow_le_pow_left hk2 2
    have h34 := Nat.pow_lt_pow_right (by omega : 1 < k) (by decide : 3 < 4)
    omega
  have henv := choose_le_mul_primePowerEnvelope hkN hA hlarge
  have hmix := prime_power_envelope_le_mixed_chain hN (by omega : k+1 ≤ N) (by omega : Nat.sqrt N < k+1)
  have hpow := mixedChain_lt_four_pow_add_sqrt hN (by omega : k+1 ≤ N) (by omega : Nat.sqrt N < k+1)
    (hcube.trans_le (Nat.pow_le_pow_left (by omega : k ≤ k+1) 3))
  have hchoose : N.choose k ≤ N*4^(k+1+Nat.sqrt N) :=
    henv.trans (Nat.mul_le_mul hAN (hmix.trans hpow.le))
  have hcentral : 4^k ≤ (2*k)*(2*k).choose k := by
    simpa [Nat.centralBinom_eq_two_mul_choose,mul_assoc,mul_left_comm,mul_comm] using
      Nat.four_pow_le_two_mul_self_mul_centralBinom k (by omega)
  have hratio := choose_four_mul_ge_two_pow_mul_choose k
  have hmono := Nat.choose_le_choose k h4
  have h8 : 8^k ≤ (2*k)*N.choose k := by
    calc
      8^k = 2^k*4^k := by rw [←mul_pow]; norm_num
      _ ≤ 2^k*((2*k)*(2*k).choose k) := Nat.mul_le_mul_left _ hcentral
      _ = (2*k)*(2^k*(2*k).choose k) := by ring
      _ ≤ (2*k)*(4*k).choose k := Nat.mul_le_mul_left _ hratio
      _ ≤ (2*k)*N.choose k := Nat.mul_le_mul_left _ hmono
  have h2 : 2^k ≤ (8*k*N)*4^(Nat.sqrt N) := by
    have H := h8.trans (Nat.mul_le_mul_left (2*k) hchoose)
    have he8 : (8 : ℕ)^k=4^k*2^k := by rw [←mul_pow]; norm_num
    rw [he8] at H
    have H' : 4^k*2^k ≤ 4^k*((8*k*N)*4^(Nat.sqrt N)) := by
      have he : (2*k)*(N*4^(k+1+Nat.sqrt N)) =
          4^k*((8*k*N)*4^(Nat.sqrt N)) := by
        simp only [pow_add, pow_one]
        ring
      rwa [he] at H
    exact Nat.le_of_mul_le_mul_left H' (pow_pos (by decide) _)
  have hNk2 : N ≤ k^2 := by
    by_contra! hh
    have H := Nat.pow_le_pow_left hh.le 2
    have h34 := Nat.pow_lt_pow_right (by omega : 1 < k) (by decide : 3 < 4)
    rw [←pow_mul] at H
    norm_num only [Nat.reduceMul] at H
    omega
  have hpoly : 8*k*N ≤ 2^(k/3) := by
    have H := Nat.mul_le_mul_left (8*k) hNk2
    have he : 8*k*k^2=8*k^3 := by ring
    rw [he] at H
    exact H.trans (eight_mul_cube_le_two_pow_div_three hk)
  have hexp : 2^k ≤ 2^(k/3+2*Nat.sqrt N) := by
    calc
      2^k ≤ (8*k*N)*4^(Nat.sqrt N) := h2
      _ ≤ 2^(k/3)*4^(Nat.sqrt N) := Nat.mul_le_mul_right _ hpoly
      _ = 2^(k/3+2*Nat.sqrt N) := by rw [show 4=2^2 by decide,←pow_mul,pow_add]
  have hkle : k ≤ k/3+2*Nat.sqrt N := by
    by_contra! h
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) h).not_ge hexp
  have hk3 : k ≤ 3*Nat.sqrt N := by omega
  have hs4 : (Nat.sqrt N)^4 ≤ N^2 := by
    simpa only [←pow_mul] using Nat.pow_le_pow_left (Nat.sqrt_le' N) 2
  have hsprod : (Nat.sqrt N)^4 < 27*(Nat.sqrt N)^3 := by
    have H := hs4.trans_lt (hcube.trans_le (Nat.pow_le_pow_left hk3 3))
    simpa only [mul_pow,show (3 : ℕ)^3=27 by norm_num] using H
  have hs27 : Nat.sqrt N < 27 :=
    Nat.lt_of_mul_lt_mul_right (by simpa [pow_succ,mul_comm] using hsprod :
      Nat.sqrt N*(Nat.sqrt N)^3 < 27*(Nat.sqrt N)^3)
  have H := Nat.lt_succ_sqrt N
  have hlast : (Nat.sqrt N+1)*(Nat.sqrt N+1) ≤ 27*27 :=
    Nat.mul_le_mul (by omega) (by omega)
  have h729 := H.trans_le hlast
  omega

/-- The product lower bound retains the factorial denominator, which is
needed for the exceptional block length six. -/
theorem scaled_binomial_lower {N k : ℕ} (h4 : 4*k ≤ N) :
    (3*N)^k ≤ 4^k*k.factorial*N.choose k := by
  have H : (∏ j ∈ range k, 3*N) ≤ ∏ j ∈ range k, 4*(N-j) := by
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro j hj
    have hj' := mem_range.mp hj
    omega
  simpa only [prod_const,card_range,prod_mul_distrib,←Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_factorial_mul_choose,mul_assoc] using H

theorem small_large_part_endpoint_lt {N k A : ℕ} (hk5 : 5 ≤ k) (hk300 : k < 300)
    (h4 : 4*k ≤ N) (hA : 0 < A) (hAN : 4*A ≤ N)
    (hlarge : ∀ p r, p.Prime → k+1 < p → p^r ∣ N.choose k → p^r ∣ A) : N < 3126 := by
  obtain ⟨hpi,hnum⟩ := shifted_small_primeCounting_power_checked hk5 hk300
  have hN : 0 < N := by omega
  have hbin := scaled_binomial_lower h4
  have hchoose := choose_le_mul_n_pow_primeCounting hN (by omega) hA hlarge
  have H : 4*3^k*N^k ≤ 4^k*k.factorial*N^(Nat.primeCounting (k+1)+1) := by
    calc
      4*3^k*N^k = 4*(3*N)^k := by rw [mul_pow]; ring
      _ ≤ 4*(4^k*k.factorial*N.choose k) := Nat.mul_le_mul_left 4 hbin
      _ ≤ 4*(4^k*k.factorial*(A*N^(Nat.primeCounting (k+1)))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hchoose)
      _ = 4^k*k.factorial*((4*A)*N^(Nat.primeCounting (k+1))) := by ring
      _ ≤ 4^k*k.factorial*(N*N^(Nat.primeCounting (k+1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hAN)
      _ = 4^k*k.factorial*N^(Nat.primeCounting (k+1)+1) := by rw [pow_succ]; ring
  have H' : (4*3^k*N^(k-(Nat.primeCounting (k+1)+1)))*N^(Nat.primeCounting (k+1)+1) ≤
      (4^k*k.factorial)*N^(Nat.primeCounting (k+1)+1) := by
    simpa only [mul_assoc,←pow_add,Nat.sub_add_cancel hpi] using H
  have hc := Nat.le_of_mul_le_mul_right H' (pow_pos hN _)
  by_contra! hN3126
  apply hnum.not_ge
  exact (Nat.mul_le_mul_left (4*3^k) (Nat.pow_le_pow_left hN3126 _)).trans hc

theorem small_large_part_quarter {N k A : ℕ} (hN : 50 ≤ N) (hk2 : 2*k ≤ N)
    (hA : 0 < A) (hAN : 4*A ≤ N)
    (hlarge : ∀ p r, p.Prime → k+1 < p → p^r ∣ N.descFactorial k → p^r ∣ A) :
    4*k ≤ N := by
  by_contra! h4
  obtain ⟨p,hp,hl,hu⟩ := Nagura.exists_prime_between (3*N/4) (by omega)
  have hpn : p ≤ N := by omega
  have hpk : k+1 < p := by omega
  have hi : N-p < k := by omega
  have hdiv : p ∣ N.descFactorial k := by
    have hterm : N-(N-p) ∣ N.descFactorial k := by
      rw [Nat.descFactorial_eq_prod_range]
      exact dvd_prod_of_mem (fun j => N-j) (mem_range.mpr hi)
    simpa only [Nat.sub_sub_self hpn] using hterm
  have hd : p ∣ A := by simpa only [pow_one] using
    (hlarge p 1 hp hpk (by simpa only [pow_one] using hdiv))
  have hpA := Nat.le_of_dvd hA hd
  omega

/-- Every possible small large-prime part in the sharp range is reduced
to block lengths at most four or to a completely finite rectangle. -/
theorem small_large_part_finite_reduction {N k A : ℕ} (hN : 50 ≤ N) (hk : 0 < k)
    (hk2 : 2*k ≤ N) (hA : 0 < A) (hAN : 4*A ≤ N)
    (hlarge : ∀ p r, p.Prime → k+1 < p → p^r ∣ N.descFactorial k → p^r ∣ A) :
    k ≤ 4 ∨ (k < 300 ∧ N < 3126) := by
  have h4 := small_large_part_quarter hN hk2 hA hAN hlarge
  have hd : N.choose k ∣ N.descFactorial k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact dvd_mul_left _ _
  have hc : ∀ p r, p.Prime → k+1 < p → p^r ∣ N.choose k → p^r ∣ A :=
    fun p r hp hpk hpdiv => hlarge p r hp hpk (hpdiv.trans hd)
  have hk300 : k < 300 := by
    by_contra! h300
    exact not_small_large_part_of_large_block h300 h4 hA (by omega) hc
  rcases le_or_gt k 4 with h | h
  · exact Or.inl h
  · exact Or.inr ⟨hk300,small_large_part_endpoint_lt (by omega) hk300 h4
      hA hAN hc⟩

end TaylorGalois.Factorial.ShiftedLargePart
