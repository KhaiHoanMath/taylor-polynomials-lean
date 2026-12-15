import TaylorGalois.NumericalLossSieveCore
import TaylorGalois.NumericalLossLargeDivisor

/-!
# Actual block-avoiding primes from the explicit packet lower bound

Every exceptional-set upper bound is proved from the manuscript's numerical
hypotheses. The lower bound for the total packet is retained explicitly:
this module does not assume, or claim to prove, the missing explicit prime
estimate in arithmetic progressions.
-/

noncomputable section
namespace TaylorGalois.Primes.NumericalLoss
open Finset Nat
open scoped Classical

/-- The smaller block factor costs less than two thirds of the expected
packet count. Its prime divisor and the lifted progression are constructed
from a nonempty discarded set of actual indices. -/
theorem small_block_divisor_bound (S : Finset ℕ) (j : ℕ → ℕ)
    {a : ℤ} {b c n Q m r u : ℕ} {kappa : ℝ}
    (hn : Real.exp 60 ≤ (n : ℝ)) (hQ : 0 < Q) (h6 : 6 ∣ Q) (hcQ : c ∣ Q)
    (hQlog : (Q : ℝ) ≤ 5*Real.log n) (hkappa : 1/8 ≤ kappa)
    (hm : 2 ≤ m) (hmr : m ≤ r) (hfactor : n=m*r)
    (hprime : ∀ p ∈ S, p.Prime)
    (hlower : ∀ p ∈ S, 6*kappa*n < (p : ℝ))
    (hupper : ∀ p ∈ S, (p : ℝ) ≤ 7*kappa*n)
    (hmod : ∀ p ∈ S, p ≡ u [MOD Q])
    (hindex : ∀ p ∈ S, a+b*(j p : ℤ)=(c : ℤ)*p ∧ (j p).Coprime Q) :
    ((S.filter fun p => m ∣ j p).card : ℝ) <
      (2/3)*(kappa*n/((Q.totient : ℝ)*Real.log n)) := by
  let A := S.filter fun p => m ∣ j p
  change (A.card : ℝ) < _
  rcases A.eq_empty_or_nonempty with hA | ⟨p0, hp0⟩
  · rw [hA, card_empty, Nat.cast_zero]
    have hn0 : (0 : ℝ) < n := (Real.exp_pos 60).trans_le hn
    have ht : 60 ≤ Real.log n := (Real.le_log_iff_exp_le hn0).mpr hn
    have htpos : 0 < Real.log n := by linarith
    have hkpos : 0 < kappa := by linarith
    have hphi : (0 : ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
    positivity
  · have hp0' : p0 ∈ S ∧ m ∣ j p0 := mem_filter.mp hp0
    have hmQ : m.Coprime Q :=
      Nat.Coprime.of_dvd_left hp0'.2 (hindex p0 hp0'.1).2
    let ell := m.minFac
    have hell : ell.Prime := Nat.minFac_prime (by omega)
    have helld : ell ∣ m := Nat.minFac_dvd m
    have hellQ : ell.Coprime Q := hmQ.of_dvd_left helld
    have hell_not_dvd : ¬ ell ∣ Q := hell.coprime_iff_not_dvd.mp hellQ
    have hell2 : ell ≠ 2 := by
      intro he
      apply hell_not_dvd
      simpa only [he] using dvd_trans (by decide : 2 ∣ 6) h6
    have hell3 : ell ≠ 3 := by
      intro he
      apply hell_not_dvd
      simpa only [he] using dvd_trans (by decide : 3 ∣ 6) h6
    have hellodd : ell%2=1 := Nat.odd_iff.mp (hell.odd_of_ne_two hell2)
    have hell5 : 5 ≤ ell := by have h := hell.two_le; omega
    have hm_sq : m^2 ≤ n := by
      rw [hfactor, pow_two]
      exact Nat.mul_le_mul_left m hmr
    have hm_sqrt : (m : ℝ) ≤ Real.sqrt n :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast hm_sq)
    have hellm : ell ≤ m := Nat.le_of_dvd (by omega) helld
    have hellsqrt : (ell : ℝ) ≤ Real.sqrt n :=
      (by exact_mod_cast hellm : (ell : ℝ) ≤ m).trans hm_sqrt
    apply index_divisor_prime_card_lt A hn hQ hell hell5 hcQ
      (x := 6*kappa*n) (by positivity) hQlog hellsqrt hkappa
    · intro p hp
      exact hprime p (mem_filter.mp hp).1
    · intro p hp
      exact hlower p (mem_filter.mp hp).1
    · intro p hp
      have h := hupper p (mem_filter.mp hp).1
      nlinarith
    · intro p hp
      exact hmod p (mem_filter.mp hp).1
    · intro p hp
      obtain ⟨hpS, hdiv⟩ := mem_filter.mp hp
      exact ⟨j p, (hindex p hpS).1, (hindex p hpS).2, helld.trans hdiv⟩

/-- More than one tenth of the expected count survives both block divisors
and the permitted coefficient failures. The total-packet lower bound is
an explicit hypothesis, while every loss is proved. -/
theorem block_survivor_card (S E : Finset ℕ) (j : ℕ → ℕ)
    {a : ℤ} {b c n Q m r u : ℕ} {kappa : ℝ}
    (hn : Real.exp 60 ≤ (n : ℝ)) (hQ : 0 < Q) (h6 : 6 ∣ Q) (hc : 0 < c)
    (hcQ : c ∣ Q) (hQlog : (Q : ℝ) ≤ 5*Real.log n) (hkappa : 1/8 ≤ kappa)
    (hm : 2 ≤ m) (hmr : m ≤ r) (hfactor : n=m*r)
    (hprime : ∀ p ∈ S, p.Prime)
    (hlower : ∀ p ∈ S, 6*kappa*n < (p : ℝ))
    (hupper : ∀ p ∈ S, (p : ℝ) ≤ 7*kappa*n)
    (hmod : ∀ p ∈ S, p ≡ u [MOD Q])
    (hindex : ∀ p ∈ S, j p ≤ n ∧ a+b*(j p : ℤ)=(c : ℤ)*p ∧ (j p).Coprime Q)
    (hE : (E.card : ℝ) ≤ (1/100)*(kappa*n/((Q.totient : ℝ)*Real.log n)))
    (hsupply : (4/5)*(kappa*n/((Q.totient : ℝ)*Real.log n)) < (S.card : ℝ)) :
    (1/10)*(kappa*n/((Q.totient : ℝ)*Real.log n)) <
      ((S.filter fun p => p ∉ E ∧ ¬ m ∣ j p ∧ ¬ r ∣ j p).card : ℝ) := by
  let A := S.filter fun p => m ∣ j p
  let B := S.filter fun p => r ∣ j p
  let W := S.filter fun p => p ∉ E ∧ ¬ m ∣ j p ∧ ¬ r ∣ j p
  have hA : (A.card : ℝ) < (2/3)*(kappa*n/((Q.totient : ℝ)*Real.log n)) :=
    small_block_divisor_bound S j hn hQ h6 hcQ hQlog hkappa hm hmr hfactor
      hprime hlower hupper hmod (fun p hp => (hindex p hp).2)
  have hm_sq : m^2 ≤ n := by
    rw [hfactor, pow_two]
    exact Nat.mul_le_mul_left m hmr
  have hm_sqrt : m ≤ n.sqrt := Nat.le_sqrt'.mpr hm_sq
  have hdiv_eq : n/r=m := by
    rw [hfactor, Nat.mul_div_cancel _ (show 0 < r by omega)]
  have hdiv : n/r ≤ n.sqrt := by
    rw [hdiv_eq]
    exact hm_sqrt
  have hB : (B.card : ℝ) < (1/100)*(kappa*n/((Q.totient : ℝ)*Real.log n)) := by
    apply large_index_divisor_bound hn hQ hQlog hkappa hc hdiv B
    intro p hp
    obtain ⟨hpS, hdiv⟩ := mem_filter.mp hp
    exact ⟨j p, (hindex p hpS).1, (hindex p hpS).2.1, hdiv⟩
  have hcover : S ⊆ ((W ∪ E) ∪ A) ∪ B := by
    intro p hp
    simp only [mem_union, W, A, B, mem_filter]
    by_cases hpe : p ∈ E
    · exact Or.inl (Or.inl (Or.inr hpe))
    by_cases hpm : m ∣ j p
    · exact Or.inl (Or.inr ⟨hp, hpm⟩)
    by_cases hpr : r ∣ j p
    · exact Or.inr ⟨hp, hpr⟩
    exact Or.inl (Or.inl (Or.inl ⟨hp, hpe, hpm, hpr⟩))
  have hcard : S.card ≤ W.card+E.card+A.card+B.card := by
    have h0 := card_le_card hcover
    have h1 := card_union_le W E
    have h2 := card_union_le (W ∪ E) A
    have h3 := card_union_le ((W ∪ E) ∪ A) B
    omega
  have hcardR : (S.card : ℝ) ≤ W.card+E.card+A.card+B.card := by exact_mod_cast hcard
  have hn0 : (0 : ℝ) < n := (Real.exp_pos 60).trans_le hn
  have ht : 60 ≤ Real.log n := (Real.le_log_iff_exp_le hn0).mpr hn
  have htpos : 0 < Real.log n := by linarith
  have hkpos : 0 < kappa := by linarith
  have hphi : (0 : ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hT : 0 < kappa*n/((Q.totient : ℝ)*Real.log n) := by positivity
  change _ < (W.card : ℝ)
  linarith

/-- The surviving prime is accompanied by its actual bounded Newton index.
Only the displayed total-prime lower bound remains a distribution input. -/
theorem exists_block_avoiding_prime (S E : Finset ℕ)
    {a : ℤ} {b c n Q m r u : ℕ} {kappa : ℝ}
    (hn : Real.exp 60 ≤ (n : ℝ)) (hQ : 0 < Q) (h6 : 6 ∣ Q) (hc : 0 < c)
    (hcQ : c ∣ Q) (hQlog : (Q : ℝ) ≤ 5*Real.log n) (hkappa : 1/8 ≤ kappa)
    (hm : 2 ≤ m) (hmr : m ≤ r) (hfactor : n=m*r)
    (hprime : ∀ p ∈ S, p.Prime)
    (hlower : ∀ p ∈ S, 6*kappa*n < (p : ℝ))
    (hupper : ∀ p ∈ S, (p : ℝ) ≤ 7*kappa*n)
    (hmod : ∀ p ∈ S, p ≡ u [MOD Q])
    (hindex : ∀ p ∈ S, ∃ j : ℕ,
      j ≤ n ∧ a+b*(j : ℤ)=(c : ℤ)*p ∧ j.Coprime Q)
    (hE : (E.card : ℝ) ≤ (1/100)*(kappa*n/((Q.totient : ℝ)*Real.log n)))
    (hsupply : (4/5)*(kappa*n/((Q.totient : ℝ)*Real.log n)) < (S.card : ℝ)) :
    ∃ p ∈ S, p ∉ E ∧ ∃ j : ℕ,
      j ≤ n ∧ a+b*(j : ℤ)=(c : ℤ)*p ∧ j.Coprime Q ∧ ¬ m ∣ j ∧ ¬ r ∣ j := by
  choose! j hj he hcop using hindex
  let W := S.filter fun p => p ∉ E ∧ ¬ m ∣ j p ∧ ¬ r ∣ j p
  have hcount := block_survivor_card S E j hn hQ h6 hc hcQ hQlog hkappa hm hmr
    hfactor hprime hlower hupper hmod (fun p hp => ⟨hj p hp, he p hp, hcop p hp⟩)
    hE hsupply
  have hn0 : (0 : ℝ) < n := (Real.exp_pos 60).trans_le hn
  have ht : 60 ≤ Real.log n := (Real.le_log_iff_exp_le hn0).mpr hn
  have htpos : 0 < Real.log n := by linarith
  have hkpos : 0 < kappa := by linarith
  have hphi : (0 : ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hpos : (0 : ℝ) < W.card :=
    (by positivity : (0 : ℝ) < (1/10)*(kappa*n/((Q.totient : ℝ)*Real.log n))).trans hcount
  obtain ⟨p, hp⟩ := card_pos.mp (by exact_mod_cast hpos : 0 < W.card)
  obtain ⟨hpS, hpE, hpm, hpr⟩ := mem_filter.mp hp
  exact ⟨p, hpS, hpE, j p, hj p hpS, he p hpS, hcop p hpS, hpm, hpr⟩

end TaylorGalois.Primes.NumericalLoss
