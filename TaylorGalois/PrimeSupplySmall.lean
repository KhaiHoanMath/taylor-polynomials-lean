import TaylorGalois.PrimeSupplySmallAux
import TaylorGalois.SekiResidue

/-!
# Odd witnesses and complementary block factors at steps four through six
-/

namespace TaylorGalois.PrimeSupply
open Finset Nat Reciprocal

variable {a : ℤ} {b n C m r : ℕ}

theorem odd_witnesses_small (h : a.natAbs.Coprime b) (hb : 4 ≤ b) (hb' : b ≤ 6)
    (hn : bound a b C ≤ n) :
    ∃ S : Finset ℕ, 2 ^ (n / 1024) < ∏ p ∈ S, p ∧
      ∀ p ∈ S, n + C + n / 200 < p ∧ ∃ j : ℕ, Witness a b n p j ∧ Odd j := by
  apply odd_witnesses_small_of_residue h hb hb' hn
  intro r hr
  exact Primes.Five.residue_product (by unfold bound at hn; omega) hr

theorem avoid_two_block (h : a.natAbs.Coprime b) (hb : 4 ≤ b) (hb' : b ≤ 6)
    (hn : bound a b C ≤ n) (hd : 2 ∣ m) (hr : n / r ≤ n.sqrt) :
    ∃ p j : ℕ, Witness a b n p j ∧ n + C < p ∧ 2 ≤ j ∧ j + 2 ≤ n ∧ ¬m ∣ j ∧ ¬r ∣ j := by
  obtain ⟨S, hprod, hS⟩ := odd_witnesses_small h hb hb' hn
  exact avoid_two_of_odd hb' hn hd hr hprod hS

end TaylorGalois.PrimeSupply
