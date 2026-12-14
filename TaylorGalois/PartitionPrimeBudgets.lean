import TaylorGalois.PartitionIsolatedPrime

/-!
# Arithmetic budgets for isolated prime selection

A positive integer at most `n` has at most `K` distinct prime factors
larger than `R` whenever `n < (R+1)^(K+1)`. Combined with the quarter-degree
cutoff, this turns the abstract collision budget into the explicit
twenty-four-parts selection used in the random Galois argument.
-/

noncomputable section
set_option Elab.async false

namespace TaylorGalois.PartitionAnatomy

open Finset
open scoped BigOperators Classical

theorem large_prime_factors_card_le {d n R K : ℕ} (hd : 0 < d) (hdn : d ≤ n)
    (hbudget : n < (R + 1) ^ (K + 1)) :
    (d.primeFactors.filter (fun p => R < p)).card ≤ K := by
  let S := d.primeFactors.filter (fun p => R < p)
  have hprod : (R + 1) ^ S.card ≤ ∏ p ∈ S, p := by
    calc
      (R + 1) ^ S.card = ∏ _p ∈ S, (R + 1) := by simp
      _ ≤ ∏ p ∈ S, p := by
        apply prod_le_prod'
        intro p hp
        have := (mem_filter.mp hp).2
        omega
  have hdiv : (∏ p ∈ S, p) ∣ d :=
    (prod_dvd_prod_of_subset S d.primeFactors (fun p => p)
      (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd d)
  have hle := (Nat.le_of_dvd hd hdiv).trans hdn
  by_contra! hcard
  have hpow : (R + 1) ^ (K + 1) ≤ (R + 1) ^ S.card :=
    Nat.pow_le_pow_right (by omega) hcard
  omega

/-- More than twenty-four small parts with large prime divisors force
one such divisor to occur in exactly one part of the whole partition. -/
theorem exists_isolated_prime_of_twenty_four {ρ : Multiset ℕ} {n B R : ℕ}
    (hpos : ∀ d ∈ ρ, 0 < d) (hs : ρ.sum ≤ n) (hB : B ≤ n / 4)
    (hgc : SmallGcdControl ρ (n / 4) R) (hbudget : n < (R + 1) ^ 9)
    (hmany : 24 < (ρ.filter (fun d => d ≤ B ∧
      ∃ p, p.Prime ∧ R < p ∧ p ∣ d)).card) :
    ∃ d p, d ∈ ρ ∧ d ≤ B ∧ p.Prime ∧ R < p ∧ p ∣ d ∧
      ρ.count d = 1 ∧ ∀ e ∈ ρ, p ∣ e → e = d := by
  apply exists_isolated_prime_of_budget (q := 3) (K := 8) hpos hB hgc
    (large_parts_card_le_three hs) ?_ hmany
  intro d hd _hdlarge
  apply large_prime_factors_card_le (hpos d hd) ?_ hbudget
  have hds : d ≤ ρ.sum := Multiset.single_le_sum (fun k _ => Nat.zero_le k) d hd
  exact hds.trans hs

end TaylorGalois.PartitionAnatomy
