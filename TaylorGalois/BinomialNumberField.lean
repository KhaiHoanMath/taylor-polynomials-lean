import TaylorGalois.BinomialIrreducible
import TaylorGalois.ReciprocalNumberField

/-! # The same irreducibility arguments over a number field -/

namespace TaylorGalois.Binomial
open Polynomial TaylorGalois.Reciprocal

theorem irreducible_B_field_of_witnesses (K : Type*) [Field K] [NumberField K]
    {a : ℤ} {d n p q j k : ℕ} (hd : d ≠ 0) (ha : ¬(d : ℤ) ∣ a)
    (wp : Witness a d n p j) (wq : Witness a d n q k) (hne : j ≠ k) (hs : j + k ≠ n)
    (hK : UnramifiedAbove K n) : Irreducible (B ((a : K) / d) n) := by
  rw [irreducible_B_iff (admissible_rat K hd ha), T_rat_map K a hd]
  exact row_irreducible_field K (u := multiplier n) wp wq hne hs
    (hK p wp.prime wp.large) (hK q wq.prime wq.large)
    (fun _ hi => multiplier_ne_zero hi)
    (fun _ hi => multiplier_unit wp.prime wp.large hi)
    (fun _ hi => multiplier_unit wq.prime wq.large hi)

/-- Central-binomial sections over a number field, provided every prime
strictly larger than the degree is unramified. -/
theorem central_irreducible_field (K : Type*) [Field K] [NumberField K] {n : ℕ}
    (hn : 1 ≤ n) (hK : UnramifiedAbove K n) : Irreducible (central K n) := by
  rw [irreducible_central_iff]
  exact half_irreducible_field K hn hK (multiplier n)
    (fun _ hj => multiplier_ne_zero hj) (fun _ hp hpn _ hj => multiplier_unit hp hpn hj)

end TaylorGalois.Binomial
