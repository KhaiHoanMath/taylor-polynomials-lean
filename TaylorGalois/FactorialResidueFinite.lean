import TaylorGalois.HalfBlockCertificates
import TaylorGalois.HalfTwinCover

/-!
# Reduced residue primes from the existing finite half-integral certificates

The first certificate family already contains primes congruent to one
modulo twelve. The later certificate family contains twin-prime pairs;
such a pair beyond three meets the class one modulo both three and four.
Consequently the same proved finite data give the prime windows needed
for further fixed Mittag--Leffler steps, without generating new primes.
-/

namespace TaylorGalois.Factorial
open Nat Finset
open scoped Classical

private theorem prime_mod_three_ne_zero {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    p % 3 ≠ 0 := by
  intro h
  have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)
  omega

/-- A twin-prime pair beyond three contains a prime congruent to one
modulo either of the two indicated moduli. -/
theorem twin_prime_one_mod {p q d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : p+2 = q) (h5 : 5 ≤ p) (hd : d=3 ∨ d=4) : p%d=1 ∨ q%d=1 := by
  rcases hd with rfl | rfl
  · have hp3 := prime_mod_three_ne_zero hp (by omega)
    have hq3 := prime_mod_three_ne_zero hq (by omega)
    omega
  · have hp2 : p%2=1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    omega

/-- The finite certificates supply the class one modulo three or four
in the upper prime window throughout `3000 ≤ N < 2^80`. -/
theorem prime_one_mod_finite {N d : ℕ} (hN : 3000 ≤ N) (hhi : N < 2^80)
    (hd : d=3 ∨ d=4) :
    ∃ p : ℕ, p.Prime ∧ 3*N < 2*p ∧ p ≤ 2*N ∧ p%d=1 := by
  by_cases hsmall : N ≤ 1036784
  · obtain ⟨L, U, hL, hLN, hNU, ⟨D⟩⟩ := Primes.HalfBlock.covering N hN hsmall
    have hnonempty : D.one.pairs.Nonempty := by
      apply Finset.card_pos.mp
      have hcount := D.one.count
      omega
    obtain ⟨x, hx⟩ := hnonempty
    obtain ⟨hp, hlo, hu, hmod, _, _⟩ := (D.one.valid x hx).1
    refine ⟨x.1, hp, by omega, by omega, ?_⟩
    rcases hd with rfl | rfl <;> omega
  · obtain ⟨L, U, hL, hLN, hNU, ⟨D⟩⟩ :=
      Primes.HalfTwin.exists_block (n := N) (by omega) hhi
    have hnonempty : D.pairs.pairs.Nonempty := by
      apply Finset.card_pos.mp
      have hcount := D.pairs.count
      omega
    obtain ⟨x, hx⟩ := hnonempty
    obtain ⟨hp, hq, he, hlo, hu, _, _⟩ := D.pairs.valid x hx
    rcases twin_prime_one_mod hp hq he (by omega : 5 ≤ x.1) hd with h | h
    · exact ⟨x.1, hp, by omega, by omega, h⟩
    · exact ⟨x.2, hq, by omega, by omega, h⟩

end TaylorGalois.Factorial
