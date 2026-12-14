import TaylorGalois.SylvesterSchur.PrimeCountingBridge
import TaylorGalois.SylvesterSchur.CaseOneThree

/-!
# An additive prime-factor threshold for long factorial blocks

This adapts the proved Sylvester--Schur envelope to the threshold `k+s`.
Only the first entropy case is needed: proportional prime intervals
will handle blocks whose length is at least one quarter of the endpoint.
The underlying envelope and central-binomial estimates are from the
vendored Coder-Osman development; the additive-threshold deductions here
do not assume a Hanson or Laishram--Shorey theorem.
-/

namespace TaylorGalois.Factorial
open Nat Finset SylvesterSchur
open scoped BigOperators

set_option maxHeartbeats 800000

theorem choose_le_primePowerEnvelope_threshold {N k t : ℕ} (hk : k ≤ N)
    (hno : ∀ p : ℕ, p.Prime → t < p → ¬p ∣ N.choose k) :
    N.choose k ≤ primePowerEnvelope N t := by
  classical
  have hne : N.choose k ≠ 0 := (Nat.choose_pos hk).ne'
  have he : N.choose k = ∏ p ∈ primesLe t, p^(N.choose k).factorization p := by
    conv_lhs => rw [←Nat.prod_factorization_pow_eq_self hne]
    simp only [Finsupp.prod]
    apply Finset.prod_subset
    · intro p hp
      have hpf : p ∈ (N.choose k).primeFactors := by rwa [←Nat.support_factorization]
      obtain ⟨hprime,hdiv,_⟩ := Nat.mem_primeFactors.mp hpf
      have hpt : p ≤ t := by
        by_contra! ht
        exact hno p hprime ht hdiv
      simp only [primesLe,mem_filter,mem_range]
      exact ⟨by omega,hprime⟩
    · intro p hp hnp
      have hz : (N.choose k).factorization p=0 := by
        rwa [Finsupp.mem_support_iff,not_not] at hnp
      simp [hz]
  rw [he]
  unfold primePowerEnvelope
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p hp
  exact Nat.pow_le_pow_right (mem_filter.mp hp).2.pos Nat.factorization_choose_le_log

theorem choose_le_n_pow_primeCounting_threshold {N k t : ℕ} (hN : 0 < N) (hk : k ≤ N)
    (hno : ∀ p : ℕ, p.Prime → t < p → ¬p ∣ N.choose k) :
    N.choose k ≤ N^Nat.primeCounting t := by
  refine (choose_le_primePowerEnvelope_threshold hk hno).trans ?_
  have henv : primePowerEnvelope N t ≤ ∏ p ∈ primesLe t, N := by
    unfold primePowerEnvelope
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ => Nat.pow_log_le_self p hN.ne')
  simpa only [prod_const,card_primesLe_eq_primeCounting] using henv

/-- A coarse elementary bound, uniform in the additive threshold. -/
theorem shifted_primeCounting_lt {k s : ℕ} (hk : 4*s+300 ≤ k) :
    3*Nat.primeCounting (k+s) < k := by
  let q := (k+s-30)/30
  have hpi : Nat.primeCounting (k+s) ≤ 10+8*(q+1) := by
    have htmp := Nat.primeCounting'_add_le (a := 30) (k := 31)
      (by decide) (by decide) (k+s-30)
    have hp31 : Nat.primeCounting' 31=10 := by decide
    have hphi : Nat.totient 30=8 := by decide
    have he : 31+(k+s-30)=k+s+1 := by omega
    simpa [he,hp31,hphi,q,Nat.primeCounting] using htmp
  have hq : 30*q ≤ k+s-30 := Nat.mul_div_le _ _
  omega

/-- If all prime divisors are below the additive threshold, the same
cubic relation as in Sylvester's argument holds once `k` dominates `s`. -/
theorem shifted_no_large_prime_cube {N k s : ℕ} (hk : 4*s+300 ≤ k) (hkN : k ≤ N)
    (hno : ∀ p : ℕ, p.Prime → k+s < p → ¬p ∣ N.choose k) :
    N^2 < k^3 := by
  have hN : 1 < N := by omega
  have hpi := shifted_primeCounting_lt hk
  have hpiK : Nat.primeCounting (k+s) ≤ k := by omega
  have hlo := pow_le_choose_mul_pow hkN
  have hhi := choose_le_n_pow_primeCounting_threshold (by omega : 0 < N) hkN hno
  have hcancel : N^(k-Nat.primeCounting (k+s)) ≤ k^k := by
    have hcomb : N^k ≤ k^k*N^Nat.primeCounting (k+s) := by
      exact hlo.trans (by simpa [mul_comm] using Nat.mul_le_mul_right (k^k) hhi)
    have hsplit : N^(k-Nat.primeCounting (k+s))*N^Nat.primeCounting (k+s) ≤
        k^k*N^Nat.primeCounting (k+s) := by
      rwa [←pow_add,Nat.sub_add_cancel hpiK]
    exact Nat.le_of_mul_le_mul_right hsplit (pow_pos (by omega) _)
  apply sq_lt_cube_of_pow_mul_lt
  have hcube : N^(3*(k-Nat.primeCounting (k+s))) ≤ k^(3*k) := by
    simpa [pow_mul,mul_comm] using Nat.pow_le_pow_left hcancel 3
  exact (Nat.pow_lt_pow_right hN (show 2*k < 3*(k-Nat.primeCounting (k+s)) by omega)).trans_le hcube

private theorem sqrt_lt_of_square_lt_cube {N k : ℕ} (hk : 1 < k) (h : N^2 < k^3) :
    Nat.sqrt N < k := by
  by_contra! hle
  have hk2 : k^2 ≤ N := by simpa only [pow_two] using Nat.le_sqrt.mp hle
  have hk4 : k^4 ≤ N^2 := by
    simpa only [←pow_mul] using Nat.pow_le_pow_left hk2 2
  have hk34 := Nat.pow_lt_pow_right hk (by decide : 3 < 4)
  omega

/-- In the small-ratio range the additive threshold contributes only
an additive error to the square-root bound for `k`. -/
theorem shifted_no_large_prime_degree_bound {N k s : ℕ} (hk : 4*s+300 ≤ k)
    (h4 : 4*k ≤ N) (hno : ∀ p : ℕ, p.Prime → k+s < p → ¬p ∣ N.choose k) :
    k ≤ 3*s+3*Nat.sqrt N := by
  have hkN : k ≤ N := by omega
  have hN : 0 < N := by omega
  have hcube := shifted_no_large_prime_cube hk hkN hno
  have hsq := sqrt_lt_of_square_lt_cube (by omega) hcube
  have htN : k+s ≤ N := by omega
  have henv := choose_le_primePowerEnvelope_threshold hkN hno
  have hmix := prime_power_envelope_le_mixed_chain hN htN (show Nat.sqrt N < k+s by omega)
  have hpow := mixedChain_lt_four_pow_add_sqrt hN htN (show Nat.sqrt N < k+s by omega)
    (hcube.trans_le (Nat.pow_le_pow_left (Nat.le_add_right k s) 3))
  have hchoose : N.choose k ≤ 4^(k+s+Nat.sqrt N) := henv.trans (hmix.trans hpow.le)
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
  have h2 : 2^k ≤ (2*k)*4^(s+Nat.sqrt N) := by
    have H := h8.trans (Nat.mul_le_mul_left (2*k) hchoose)
    have he8 : (8 : ℕ)^k=4^k*2^k := by rw [←mul_pow]; norm_num
    rw [he8] at H
    have H' : 4^k*2^k ≤ 4^k*((2*k)*4^(s+Nat.sqrt N)) := by
      simpa [pow_add,mul_assoc,mul_comm,mul_left_comm] using H
    exact Nat.le_of_mul_le_mul_left H' (pow_pos (by decide) _)
  have hlin := two_mul_le_two_pow_div_three_of_div_ge_27 (k := k) (by omega)
  have hexp : 2^k ≤ 2^(k/3+2*(s+Nat.sqrt N)) := by
    calc
      2^k ≤ (2*k)*4^(s+Nat.sqrt N) := h2
      _ ≤ 2^(k/3)*4^(s+Nat.sqrt N) := Nat.mul_le_mul_right _ hlin
      _ = 2^(k/3+2*(s+Nat.sqrt N)) := by rw [show 4=2^2 by decide,←pow_mul,pow_add]
  have hkle : k ≤ k/3+2*(s+Nat.sqrt N) := by
    by_contra! h
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) h).not_ge hexp
  omega

/-- Apart from bounded `k`, an additive prime-factor threshold can only
survive in a bounded endpoint range or in the proportional block range. -/
theorem shifted_no_large_prime_endpoint_bound {N k s : ℕ} (hk : 4*s+300 ≤ k)
    (h4 : 4*k ≤ N) (hs : s^2 ≤ N)
    (hno : ∀ p : ℕ, p.Prime → k+s < p → ¬p ∣ N.choose k) : N < 46656 := by
  have hcube := shifted_no_large_prime_cube hk (by omega) hno
  have hdegree := shifted_no_large_prime_degree_bound hk h4 hno
  have hsqrt : s ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by simpa only [pow_two] using hs)
  have hk6 : k ≤ 6*Nat.sqrt N := by omega
  have hs4 : (Nat.sqrt N)^4 ≤ N^2 := by
    simpa only [←pow_mul] using Nat.pow_le_pow_left (Nat.sqrt_le' N) 2
  have hsprod : (Nat.sqrt N)^4 < 216*(Nat.sqrt N)^3 := by
    have H := hs4.trans_lt (hcube.trans_le (Nat.pow_le_pow_left hk6 3))
    simpa only [mul_pow,show (6 : ℕ)^3=216 by norm_num] using H
  have hs216 : Nat.sqrt N < 216 := by
    exact Nat.lt_of_mul_lt_mul_right (by simpa [pow_succ,mul_comm] using hsprod :
      Nat.sqrt N*(Nat.sqrt N)^3 < 216*(Nat.sqrt N)^3)
  have H := Nat.lt_succ_sqrt N
  have hlast : (Nat.sqrt N+1)*(Nat.sqrt N+1) ≤ 216*216 :=
    Nat.mul_le_mul (by omega) (by omega)
  exact H.trans_le hlast

end TaylorGalois.Factorial
