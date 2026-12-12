/-
Portions adapted from Mathlib.NumberTheory.Bertrand.
Copyright (c) 2020 Patrick Stevens. All rights reserved.
Released under Apache 2.0 license.
Authors of the original proof: Patrick Stevens, Bolton Bailey.
-/
import Mathlib.NumberTheory.Bertrand

/-!
# A three-prime interval for the reciprocal and Catalan arguments

We strengthen the elementary Bertrand estimate in mathlib. In the small-prime
product, 1, 4 and 6 are never primes. The three unused factors of 2n pay for
the possible factor at n+1 and two exceptional primes above n+1. The remaining
estimates are the same as in the proof of Bertrand's postulate. This gives the
prime supply needed here without relying on Nagura or Ramanujan.
-/

namespace TaylorGalois.Primes
open Nat Finset

def window (n : ℕ) : Finset ℕ := (Ioc (n+1) (2*n)).filter Nat.Prime

private theorem small_count {n : ℕ} (hn : 512 ≤ n) (h : (window n).card ≤ 2)
    (A : Finset ℕ) (ha : ∀ p ∈ A, p.Prime ∧ p ≤ 2*n ∧ (p ≤ sqrt (2*n) ∨ n < p)) :
    A.card ≤ sqrt (2*n) := by
  let I := Icc 1 (sqrt (2*n))
  let T : Finset ℕ := {1, 4, 6}
  have ht : T ⊆ I := by
    have h6 : 6 ≤ sqrt (2*n) := Nat.le_sqrt.mpr (by omega)
    intro p hp
    simp only [T, mem_insert, mem_singleton] at hp
    exact mem_Icc.mpr (by omega)
  have hT : T.card = 3 := by decide
  have hI : I.card = sqrt (2*n) := by simp [I, Nat.card_Icc]
  have hi : A ⊆ (I \ T) ∪ insert (n+1) (window n) := by
    intro p hp
    obtain ⟨hp', htop, hside⟩ := ha p hp
    apply mem_union.mpr
    rcases hside with hsmall | hlarge
    · left
      refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hp'.pos, hsmall⟩, ?_⟩
      intro hmem
      simp only [T, mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl <;> norm_num at hp'
    · right
      rcases (show n+1 ≤ p by omega).eq_or_lt with h1|h1
      · exact mem_insert.mpr (.inl h1.symm)
      · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1,htop⟩, hp'⟩))
  have := (card_le_card hi).trans (card_union_le _ _)
  have := card_sdiff_add_card_eq_card ht
  have := card_insert_le (n+1) (window n)
  omega

/-- Large-degree estimate using the central binomial coefficient. -/
theorem three_large {n : ℕ} (hn : 512 ≤ n) : 2 < (window n).card := by
  by_contra! h
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  let S := (range (2*n+1)).filter (fun p => p.Prime ∧ (p ≤ 2*n/3 ∨ n < p))
  have hprod : ∏ p ∈ S, f p = n.centralBinom := by
    refine Eq.trans ?_ (prod_pow_factorization_centralBinom n)
    apply prod_filter_of_ne
    intro p _ hne
    constructor
    · by_contra hnp
      simp [f, factorization_eq_zero_of_not_prime n.centralBinom hnp] at hne
    · by_contra! hp
      have he := factorization_centralBinom_of_two_mul_self_lt_three_mul
        (show 2 < n by omega) hp.2 (by omega)
      simp [f, he] at hne
  let P (p : ℕ) := p ≤ sqrt (2*n) ∨ n < p
  have hc : (S.filter P).card ≤ sqrt (2*n) := by
    apply small_count hn h
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    obtain ⟨hp,hpm,_⟩ := mem_filter.mp hp
    exact ⟨hpm, Nat.le_of_lt_succ (mem_range.mp hp), hp'⟩
  have hsmall : ∏ p ∈ S.filter P, f p ≤ (2*n) ^ sqrt (2*n) := by
    refine (prod_le_prod' (fun p _ => show f p ≤ 2*n from
      pow_factorization_choose_le (by omega : 0 < 2*n))).trans ?_
    rw [prod_const]
    exact pow_right_mono₀ (show 1 ≤ 2*n by omega) hc
  have hmid : ∏ p ∈ S.filter (fun p => ¬ P p), f p ≤ 4 ^ (2*n/3) := by
    refine le_trans ?_ (primorial_le_four_pow (2*n/3))
    refine (prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨h1,h2⟩ := mem_filter.mp hp
      have hp' := (mem_filter.mp h1).2.1
      refine (pow_right_mono₀ hp'.one_lt.le ?_).trans (pow_one p).le
      exact factorization_choose_le_one (sqrt_lt'.mp (not_le.mp fun h => h2 (Or.inl h)))
    apply prod_le_prod_of_subset_of_one_le'
    · intro p hp
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      obtain ⟨_,hpr,hle⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (hle.resolve_right fun h => hp' (.inr h))), hpr⟩
    · exact fun p hp _ => (mem_filter.mp hp).2.one_lt.le
  have hupper : n.centralBinom ≤ (2*n) ^ sqrt (2*n) * 4 ^ (2*n/3) := by
    rw [← hprod, ← prod_filter_mul_prod_filter_not S P]
    exact Nat.mul_le_mul hsmall hmid
  have hlo := Nat.four_pow_lt_mul_centralBinom n (by omega)
  exact hlo.not_ge ((Nat.mul_le_mul_left n hupper).trans
    (by rw [← mul_assoc]; exact bertrand_main_inequality hn))

private theorem ordered {n : ℕ} (h : 2 < (window n).card) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n+1 < p ∧ p < q ∧ q < r ∧ r ≤ 2*n := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp h
  simp only [window, mem_filter, mem_Ioc] at ha hb hc
  rcases lt_or_gt_of_ne hab with h1 | h1 <;>
    rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
  · exact ⟨a,b,c,ha.2,hb.2,hc.2,ha.1.1,h1,h3,hc.1.2⟩
  · exact ⟨a,c,b,ha.2,hc.2,hb.2,ha.1.1,h2,h3,hb.1.2⟩
  · omega
  · exact ⟨c,a,b,hc.2,ha.2,hb.2,hc.1.1,h2,h1,hb.1.2⟩
  · exact ⟨b,a,c,hb.2,ha.2,hc.2,hb.1.1,h1,h2,hc.1.2⟩
  · omega
  · exact ⟨b,c,a,hb.2,hc.2,ha.2,hb.1.1,h3,h2,ha.1.2⟩
  · exact ⟨c,b,a,hc.2,hb.2,ha.2,hc.1.1,h3,h1,ha.1.2⟩

/-- The three primes used in the two-block trace obstruction in §5. -/
theorem three {n : ℕ} (hn : 24 ≤ n) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n+1 < p ∧ p < q ∧ q < r ∧ r ≤ 2*n := by
  by_cases h : 512 ≤ n
  · exact ordered (three_large h)
  by_cases h271 : 271 ≤ n
  · exact ⟨521,523,541,by norm_num,by norm_num,by norm_num,by omega,by decide,by decide,by omega⟩
  by_cases h142 : 142 ≤ n
  · exact ⟨277,281,283,by norm_num,by norm_num,by norm_num,by omega,by decide,by decide,by omega⟩
  by_cases h79 : 79 ≤ n
  · exact ⟨149,151,157,by norm_num,by norm_num,by norm_num,by omega,by decide,by decide,by omega⟩
  by_cases h49 : 49 ≤ n
  · exact ⟨83,89,97,by norm_num,by norm_num,by norm_num,by omega,by decide,by decide,by omega⟩
  by_cases h31 : 31 ≤ n
  · exact ⟨53,59,61,by norm_num,by norm_num,by norm_num,by omega,by decide,by decide,by omega⟩
  exact ⟨37,41,43,by norm_num,by norm_num,by norm_num,by omega,by decide,by decide,by omega⟩

/-- The two witnesses in the half-integral irreducibility argument in §4. -/
theorem two {n : ℕ} (hn : 2 ≤ n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n < p ∧ p < q ∧ q ≤ 2*n+1 := by
  by_cases h : 24 ≤ n
  · obtain ⟨p,q,r,hp,hq,_,h1,h2,h3,h4⟩ := three h
    exact ⟨p,q,hp,hq,by omega,h2,by omega⟩
  by_cases h15 : 15 ≤ n
  · exact ⟨29,31,by norm_num,by norm_num,by omega,by decide,by omega⟩
  by_cases h9 : 9 ≤ n
  · exact ⟨17,19,by norm_num,by norm_num,by omega,by decide,by omega⟩
  by_cases h6 : 6 ≤ n
  · exact ⟨11,13,by norm_num,by norm_num,by omega,by decide,by omega⟩
  by_cases h5 : 5 ≤ n
  · exact ⟨7,11,by norm_num,by norm_num,by omega,by decide,by omega⟩
  by_cases h3 : 3 ≤ n
  · exact ⟨5,7,by norm_num,by norm_num,by omega,by decide,by omega⟩
  exact ⟨3,5,by norm_num,by norm_num,by omega,by decide,by omega⟩

end TaylorGalois.Primes
