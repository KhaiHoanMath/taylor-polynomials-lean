import TaylorGalois.WindowResidues
import TaylorGalois.InertiaLarge
import TaylorGalois.UnramifiedSmall
import TaylorGalois.CentralRange
import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Central-binomial sections in prime power degrees

When the degree is a prime power, the two cycles are coprime precisely
when the prime below the degree does not divide the inertia index.
-/

open Finset
open TaylorGalois.Reciprocal TaylorGalois.Primes
namespace TaylorGalois.Central

variable {n q k : ℕ}

theorem coprime_window_of_index (hq : q.Prime) (he : q^k = n)
    (h : ∃ p ∈ window n, p+3 ≤ 2*n ∧ ¬ q ∣ p/2) : CoprimeWindow n := by
  obtain ⟨p,hp,hr,hdiv⟩ := h
  obtain ⟨hp,hpr⟩ := mem_filter.mp hp
  refine ⟨p,hpr,by have := mem_Ioc.mp hp; omega,hr,?_⟩
  rw [← he]
  exact (hq.coprime_iff_not_dvd.mpr hdiv).symm.pow_right k

theorem coprime_window_of_power (hn : 10000000 ≤ n) (hq : q.Prime) (he : q^k = n)
    (hq' : 4 ≤ q) : CoprimeWindow n :=
  coprime_window_of_index hq he (avoid_index hn hq')

/-- These five small degrees fill the remaining coprime windows below 26. -/
theorem coprime_window_gap (h : n = 11 ∨ n = 13 ∨ n = 22 ∨ n = 23 ∨ n = 25) :
    CoprimeWindow n := by
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ⟨13, by decide⟩
  · exact ⟨17, by decide⟩
  · exact ⟨31, by decide⟩
  · exact ⟨29, by decide⟩
  · exact ⟨29, by decide⟩

theorem field_prime_power_small (F : Type*) [Field F] [NumberField F]
    (hn : n ≤ 10000000) (hpow : IsPrimePow n) (hF : UnramifiedAbove F n) : FieldGroup F n := by
  have h0 : n ≠ 0 := fun h => not_isPrimePow_zero (h ▸ hpow)
  have h6 : n ≠ 6 := fun h => (by decide : ¬IsPrimePow (6:ℕ)) (h ▸ hpow)
  have h10 : n ≠ 10 := fun h => (by decide : ¬IsPrimePow (10:ℕ)) (h ▸ hpow)
  have h12 : n ≠ 12 := fun h => (by decide : ¬IsPrimePow (12:ℕ)) (h ▸ hpow)
  have h24 : n ≠ 24 := fun h => (by decide : ¬IsPrimePow (24:ℕ)) (h ▸ hpow)
  by_cases h : n = 11 ∨ n = 13 ∨ n = 22 ∨ n = 23 ∨ n = 25
  · exact field_of_coprime_window F (coprime_window_gap h) hF
  exact unramified_classification F (by omega) hF

/-- For the bases 2 and 3, residue classes modulo 4 and 3 give
the required index. Larger bases use the product estimate. -/
theorem coprime_window_prime_power (hn : 10000000 ≤ n) (hpow : IsPrimePow n) :
    CoprimeWindow n := by
  obtain ⟨q,k,hq,_,he⟩ := hpow
  rw [← Nat.prime_iff] at hq
  have := hq.two_le
  rcases (show q = 2 ∨ q = 3 ∨ 4 ≤ q by omega) with rfl|rfl|h
  · obtain ⟨p,hp,hl,hr⟩ := residue_window hn (d := 4) (r := 3) (by decide) (by decide)
    exact coprime_window_of_index hq he ⟨p,hp,by omega,by omega⟩
  · obtain ⟨p,hp,hl,hr⟩ := residue_window hn (d := 3) (r := 2) (by decide) (by decide)
    exact coprime_window_of_index hq he ⟨p,hp,by omega,by omega⟩
  · exact coprime_window_of_power hn hq he h

/-- Theorem D over the rationals in every prime power degree. -/
theorem exact_prime_power (hpow : IsPrimePow n) : ExactGroup n := by
  rcases le_total 10000000 n with h|h
  · exact exact_of_coprime_window (coprime_window_prime_power h hpow)
  · have h0 : n ≠ 0 := fun he => not_isPrimePow_zero (he ▸ hpow)
    exact certified (by omega) h

/-- Theorem D over an unramified number field in every prime power degree. -/
theorem field_prime_power (F : Type*) [Field F] [NumberField F]
    (hpow : IsPrimePow n) (hF : UnramifiedAbove F n) : FieldGroup F n := by
  rcases le_total 10000000 n with h|h
  · exact field_of_coprime_window F (coprime_window_prime_power h hpow) hF
  · exact field_prime_power_small F h hpow hF

end TaylorGalois.Central
