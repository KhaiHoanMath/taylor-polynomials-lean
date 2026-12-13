import TaylorGalois.PrimeSupplyThreshold
import TaylorGalois.ReciprocalWeights
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Large primes lost to nonunit multipliers

The product estimate from PrimeSupplyRows allows one to discard both
a set of primes of controlled product and a set of specified indices.
We use the resulting pair of noncomplementary indices to prove the
irreducibility assertion of Corollary 4.12. The explicit allowance is
exponential in the degree, so it also covers a subexponential product
of bad primes with a starting point depending on the array.
-/

open Finset Filter
open scoped Classical Topology

namespace TaylorGalois
open Reciprocal PrimeSupply

variable {a : ℤ} {b n p j : ℕ} {u : ℕ → ℚ} {C : ℝ}

namespace PrimeSupply

/-- An index can be chosen outside a prescribed set even after removing
all primes in E. -/
theorem witness_after_loss {c : ℕ} (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hn : bound a b c ≤ n) {E : Finset ℕ} (he : ∀ p ∈ E, p.Prime)
    (hl : (∏ p ∈ E, p) ≤ 2^(n/32)) (s : Finset ℕ) (hs : s.card ≤ n.sqrt) :
    ∃ p j : ℕ, n+c < p ∧ p ∉ E ∧ j ∉ s ∧ Witness a b n p j := by
  obtain ⟨S, hp, hS⟩ := witness_product h hb hn s hs
  have hns : ¬ S ⊆ E := by
    intro hsub
    have hle : (∏ p ∈ S, p) ≤ ∏ p ∈ E, p :=
      prod_le_prod_of_subset_of_one_le' hsub (fun p hm _ => (he p hm).pos)
    exact hp.not_ge (hle.trans hl)
  obtain ⟨p, hm, hne⟩ := not_subset.mp hns
  obtain ⟨hp, j, hj, hw⟩ := hS p hm
  exact ⟨p, j, hp, hne, hj, hw⟩

end PrimeSupply

namespace Reciprocal

/-- The large prime divisors of the numerators and denominators of
the multipliers in a single row. -/
noncomputable def badPrimes (C : ℝ) (n : ℕ) (u : ℕ → ℚ) : Finset ℕ :=
  ((range (n+1)).biUnion (fun i =>
    (u i).num.natAbs.primeFactors ∪ (u i).den.primeFactors)).filter
      (fun p => (n:ℝ) + C < p)

theorem mem_badPrimes :
    p ∈ badPrimes C n u ↔ (n:ℝ) + C < p ∧
      ∃ i ≤ n, p ∈ (u i).num.natAbs.primeFactors ∨ p ∈ (u i).den.primeFactors := by
  simp [badPrimes, and_comm]

theorem badPrimes_prime (hp : p ∈ badPrimes C n u) : p.Prime := by
  obtain ⟨i, _, h | h⟩ := (mem_badPrimes.mp hp).2
  · exact Nat.prime_of_mem_primeFactors h
  · exact Nat.prime_of_mem_primeFactors h

theorem unit_outside_badPrimes (hu : ∀ i ≤ n, u i ≠ 0)
    (hp : p.Prime) (hl : (n:ℝ) + C < p) (he : p ∉ badPrimes C n u)
    {i : ℕ} (hi : i ≤ n) : padicValRat p (u i) = 0 := by
  have hnum : ¬p ∣ (u i).num.natAbs := by
    intro hd
    exact he (mem_badPrimes.mpr ⟨hl, i, hi, .inl (Nat.mem_primeFactors.mpr
      ⟨hp, hd, Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr (hu i hi))⟩)⟩)
  have hden : ¬p ∣ (u i).den := by
    intro hd
    exact he (mem_badPrimes.mpr ⟨hl, i, hi, .inr (Nat.mem_primeFactors.mpr
      ⟨hp, hd, (u i).den_ne_zero⟩)⟩)
  simp [padicValRat, padicValInt, padicValNat.eq_zero_of_not_dvd hnum,
    padicValNat.eq_zero_of_not_dvd hden]

/-- The distinct-prime product D* in Corollary 4.12. -/
noncomputable def badProduct (C : ℝ) (n : ℕ) (u : ℕ → ℚ) : ℕ :=
  ∏ p ∈ badPrimes C n u, p

theorem badProduct_pos : 0 < badProduct C n u :=
  prod_pos (fun _ hp => (badPrimes_prime hp).pos)

/-- Excluding all primes supporting a numerator or denominator suffices
for the vertex and integrality conditions. -/
theorem goodWeights_outside_badPrimes (hu : ∀ i ≤ n, u i ≠ 0)
    (hp : n + ⌊C⌋₊ < p) (he : p ∉ badPrimes C n u) (w : Witness a b n p j) :
    GoodWeights n p j u := by
  have hreal : (n:ℝ) + ⌊C⌋₊ + 1 ≤ p := by exact_mod_cast hp
  have hval := fun i (hi : i ≤ n) => unit_outside_badPrimes hu w.prime
    (show (n:ℝ) + C < p by linarith [Nat.lt_floor_add_one C]) he hi
  exact ⟨fun i hi => (hval i hi).ge, fun i hi => hval i (by have := w.le; omega)⟩

/-- Express a subexponential product as an eventual integer bound for
each fixed exponential rate. -/
theorem eventually_badProduct_le {K : ℕ} (hK : 0 < K) (v : ℕ → ℕ → ℚ)
    (hl : Tendsto (fun n => Real.log (badProduct C n (v n)) / (n:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, badProduct C n (v n) ≤ 2^(n/K) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop K,
    hl.eventually (gt_mem_nhds (show 0 < Real.log 2 / (2*K) by positivity))]
    with n hn ht
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hr := (div_lt_iff₀ hp).mp ht
  have hk : (n:ℝ) ≤ 2*K * ((n/K:ℕ):ℝ) := by
    have hq : 0 < n/K := Nat.div_pos hn hK
    have hkn : n/K + 1 ≤ 2 * (n/K) := by omega
    have h : n ≤ 2*K*(n/K) := (Nat.lt_mul_div_succ n hK).le.trans
      ((Nat.mul_le_mul_left K hkn).trans (by rw [← mul_assoc, mul_comm K 2]))
    exact_mod_cast h
  have hd : 0 < (badProduct C n (v n) : ℝ) := by exact_mod_cast badProduct_pos
  have hle : (badProduct C n (v n) : ℝ) ≤ 2^(n/K) := by
    apply (Real.log_le_log_iff hd (by positivity)).mp
    rw [Real.log_pow]
    refine hr.le.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hk hlog.le]
  exact_mod_cast hle

variable (F : Type*) [Field F] [NumberField F]

/-- Only three multipliers must be units. A controlled set of indices
can be set aside in addition to the primes in E. -/
theorem row_irreducible_of_good_weights {c : ℕ} (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hn : bound a b c ≤ n) (hF : UnramifiedAbove F n)
    (hu : ∀ i ≤ n, u i ≠ 0) {E s : Finset ℕ}
    (he : ∀ p ∈ E, p.Prime) (hl : (∏ p ∈ E, p) ≤ 2^(n/32))
    (hs : s.card + 3 ≤ n.sqrt)
    (hw : ∀ p j, n+c < p → p ∉ E → j ∉ s → Witness a b n p j → GoodWeights n p j u) :
    Irreducible ((row a b n u).map (Rat.castHom F)) := by
  obtain ⟨p, j, hp, hep, hj, wp⟩ := witness_after_loss h hb hn he hl s (by omega)
  have hh : (insert j (insert (n-j) s)).card ≤ n.sqrt := by
    have := card_insert_le (n-j) s
    have := card_insert_le j (insert (n-j) s)
    omega
  obtain ⟨q, k, hq, heq, hk, wq⟩ := witness_after_loss h hb hn he hl _ hh
  simp only [mem_insert, not_or] at hk
  have h₁ := wp.le
  exact weighted_irreducible F wp wq (by omega) (by omega) hF hu
    (hw _ _ hp hep hj wp) (hw _ _ hq heq hk.2.2 wq)

/-- Explicit prime loss. All large-prime nonunits together may
cost up to 2^(n/32) in distinct prime factors. -/
theorem row_irreducible_of_badProduct (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hC : 0 ≤ C)
    (hn : threshold F a b C ≤ n) (hu : ∀ i ≤ n, u i ≠ 0)
    (hl : badProduct C n u ≤ 2^(n/32)) :
    Irreducible ((row a b n u).map (Rat.castHom F)) := by
  obtain ⟨hn', hF⟩ := threshold_spec F hb hC hn
  have hs : (∅ : Finset ℕ).card + 3 ≤ n.sqrt := by
    rw [card_empty]
    apply Nat.le_sqrt.mpr
    unfold bound at hn'
    omega
  refine row_irreducible_of_good_weights F h hb hn' hF hu
    (E := badPrimes C n u) (fun _ hp => badPrimes_prime hp) hl hs ?_
  intro p j hp he _ w
  exact goodWeights_outside_badPrimes hu hp he w

/-- Irreducibility in the subexponential case of Corollary 4.12. -/
theorem eventually_irreducible_of_subexponential (h : a.natAbs.Coprime b)
    (hb : 2 ≤ b) (hC : 0 ≤ C) (v : ℕ → ℕ → ℚ)
    (hv : ∀ n, 1 ≤ n → ∀ i ≤ n, v n i ≠ 0)
    (hl : Tendsto (fun n => Real.log (badProduct C n (v n)) / (n:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, Irreducible ((row a b n (v n)).map (Rat.castHom F)) := by
  filter_upwards [eventually_ge_atTop (threshold F a b C), eventually_ge_atTop 1,
    eventually_badProduct_le (by decide : 0 < 32) v hl] with n hn hn' hle
  exact row_irreducible_of_badProduct F h hb hC hn (hv n hn') hle

end Reciprocal
end TaylorGalois
