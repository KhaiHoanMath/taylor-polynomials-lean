import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-! # The factor of three in the explicit progression modulus -/

namespace TaylorGalois.Primes.NumericalLoss
open Finset

/-- When six divides the modulus, at most one third of its residue classes
are units. Count the two possible residues in each block of six. -/
theorem three_mul_totient_le {Q : ℕ} (h6 : 6 ∣ Q) : 3*Q.totient ≤ Q := by
  classical
  obtain ⟨k, rfl⟩ := h6
  let S := (range (6*k)).filter fun a => (6*k).Coprime a
  have hcard : S.card ≤ (range k ×ˢ ({1,5} : Finset ℕ)).card := by
    apply card_le_card_of_injOn (fun a => (a/6,a%6))
    · intro a ha
      obtain ⟨haR, haC⟩ := mem_filter.mp ha
      have haL := mem_range.mp haR
      have ha6 : a.Coprime 6 := haC.symm.of_dvd_right (dvd_mul_right _ _)
      have ha2 : a%2=1 := Nat.odd_iff.mp (Nat.coprime_two_right.mp
        (ha6.of_dvd_right (by decide : 2 ∣ 6)))
      have ha3 : ¬ 3 ∣ a := Nat.prime_three.coprime_iff_not_dvd.mp
        (ha6.of_dvd_right (by decide : 3 ∣ 6)).symm
      have ha3' : a%3 ≠ 0 := fun he => ha3 (Nat.dvd_of_mod_eq_zero he)
      have haR6 : a%6=1 ∨ a%6=5 := by omega
      change (a/6,a%6) ∈ range k ×ˢ ({1,5} : Finset ℕ)
      exact mem_product.mpr ⟨mem_range.mpr (by omega), by simpa using haR6⟩
    · intro a ha b hb hab
      have hq := congrArg Prod.fst hab
      have hr := congrArg Prod.snd hab
      dsimp only at hq hr
      omega
  have hcard' : S.card ≤ 2*k := by simpa [mul_comm] using hcard
  rw [Nat.totient_eq_card_coprime]
  change 3*S.card ≤ 6*k
  omega

end TaylorGalois.Primes.NumericalLoss
