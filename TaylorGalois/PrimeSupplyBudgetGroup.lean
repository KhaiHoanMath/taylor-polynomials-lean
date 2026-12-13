import TaylorGalois.PrimeSupplyBudgetHalf
import TaylorGalois.PrimeSupplyBudgetLarge
import TaylorGalois.PrimeSupplyBudgetMid
import TaylorGalois.PrimeSupplyBudgetThird
import TaylorGalois.PrimeSupplyThreshold
import TaylorGalois.SekiFive

/-!
# Effective Galois groups with excluded primes in every denominator

At the elementary cutoff `max (2^80) (b^4) (100*|a|) (100*c)`,
the two numerical inertia tests tolerate at most `floor (sqrt n) - 2`
excluded witness primes. The allowance is independent of the reduced
denominator and of the coefficient multipliers.
-/

namespace TaylorGalois.PrimeSupply.Budget
open Finset Nat Reciprocal Primes

variable {a : ℤ} {b C n m r : ℕ} {T : Finset ℕ}

/-- A short-support witness outside a prescribed set of indices. -/
theorem terminal_any (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hn : bound a b C ≤ n) (hT : T.card + 2 ≤ n.sqrt) :
    ∃ p j : ℕ, Witness a b n p j ∧ n + C < p ∧ 4 * (n - j) + 7 ≤ n ∧
      j + 2 ≤ n ∧ ¬(n - j) ∣ n ∧ j ∉ T := by
  by_cases h7 : 7 ≤ b
  · exact avoid_short_large_base h h7 hn hT
  obtain ⟨s, hs, hgood⟩ := forbidden_indices hT
  obtain ⟨p, j, w, hp, hj, hout⟩ :
      ∃ p j : ℕ, Witness a b n p j ∧ n + C < p ∧ 4 * (n - j) + 7 ≤ n ∧ j ∉ s := by
    by_cases h5 : b = 5
    · subst b
      exact Terminal.outside_five h hn s hs
    exact Terminal.outside h (by omega) hn s hs
  exact ⟨p, j, w, hp, hj, hgood j w.le hout⟩

/-- The block-system test outside a prescribed set of indices, for
denominators at least three. The denominator-two estimate is separate. -/
theorem avoid_block (h : a.natAbs.Coprime b) (hb : 3 ≤ b)
    (hn : bound a b C ≤ n) (hm : 2 ≤ m) (hmr : m ≤ r) (he : m * r = n)
    (hT : T.card + 2 ≤ n.sqrt) :
    ∃ p j : ℕ, Witness a b n p j ∧ n + C < p ∧ 2 ≤ j ∧ j + 2 ≤ n ∧
      ¬m ∣ j ∧ ¬r ∣ j ∧ j ∉ T := by
  have hs : m ≤ n.sqrt := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left m hmr).trans_eq he)
  have hr : n / r ≤ n.sqrt := by
    rw [← he, Nat.mul_div_cancel _ (by omega : 0 < r), he]
    exact hs
  by_cases h3 : b = 3
  · subst b
    by_cases h2 : 2 ∣ m
    · exact Third.Budget.avoid_even h hn h2 hr hT (odd_witnesses_three_bound h hn)
    exact Third.Budget.avoid_odd h hn (by omega) (Nat.odd_iff.mpr (by omega)) hs hr hT
      (window_three (by unfold bound at hn; omega))
  by_cases h7 : 7 ≤ b
  · exact avoid_block_large_base h h7 hn hm hmr he hT
  by_cases h2 : 2 ∣ m
  · exact avoid_two_block h (by omega) (by omega) hn h2 hr hT
  by_cases h3m : 3 ∣ m
  · exact avoid_three_block h (by omega) (by omega) hn h3m hr hT
  have hc : m.Coprime 6 :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm).mul_right
      ((Nat.prime_three.coprime_iff_not_dvd.mpr h3m).symm)
  exact avoid_mid_block h (by omega) (by omega) hn (by omega) hc hmr he hT

/-- Both numerical inertia tests after discarding additional indices. -/
theorem tests_after_indices (h : a.natAbs.Coprime b) (hb : 3 ≤ b)
    (hn : bound a b C ≤ n) (hT : T.card + 2 ≤ n.sqrt) :
    Inertia.Tests (fun j ↦ ∃ p, Witness a b n p j ∧ n + C < p ∧ j ∉ T) n := by
  constructor
  · obtain ⟨p, j, w, hp, hs, hk, hd, hout⟩ := terminal_any h (by omega) hn hT
    exact ⟨j, hs, hk, hd, p, w, hp, hout⟩
  · intro m r hm hmr he
    obtain ⟨p, j, w, hp, hj, hk, hmj, hrj, hout⟩ := avoid_block h hb hn hm hmr he hT
    exact ⟨j, hj, hk, hmj, hrj, p, w, hp, hout⟩

end TaylorGalois.PrimeSupply.Budget

namespace TaylorGalois.Reciprocal
open PrimeSupply Finset

variable {a : ℤ} {b c n : ℕ} {u : ℕ → ℚ} {E : Finset ℕ}

/-- Every reduced denominator admits the numerical inertia tests at
the explicit elementary bound after at most `sqrt n - 2` prime losses. -/
theorem tests_of_card (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hn : bound a b c ≤ n) (hc : E.card + 2 ≤ n.sqrt) :
    Inertia.Tests (fun j ↦ ∃ p, Witness a b n p j ∧ n + c < p ∧ p ∉ E) n := by
  by_cases h2 : b = 2
  · subst b
    exact half_tests_of_card h hn hc
  obtain ⟨s, hs, hgood⟩ := Budget.indices_of_exclusions a b n E
  apply (Budget.tests_after_indices h (by omega) hn (show s.card + 2 ≤ n.sqrt by omega)).mono
  rintro j ⟨p, w, hp, hout⟩
  exact ⟨p, w, hp, hgood p j w hout⟩

/-- Effective irreducibility and alternating containment in every
denominator, with full symmetry in odd degree. Bad witness primes may
vary with the row, provided there are at most `floor (sqrt n) - 2`. -/
theorem group_of_card (F : Type*) [Field F] [NumberField F]
    (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hn : bound a b c ≤ n)
    (hF : UnramifiedAbove F n) (hu : ∀ i ≤ n, u i ≠ 0)
    (hc : E.card + 2 ≤ n.sqrt)
    (hw : ∀ p j, n + c < p → p ∉ E → Witness a b n p j → GoodWeights n p j u) :
    let g := (row a b n u).map (Rat.castHom F)
    Irreducible g ∧ Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g = ⊤) := by
  have hi := irreducible_of_card F h hb hn hF hu hc hw
  exact ⟨hi, large_image_of_tests F (by unfold bound at hn; omega) hF hu hi
    (tests_of_card h hb hn hc) hw⟩

/-- The same finite-degree prime-loss allowance at the general
exponential threshold, with a real margin as in Theorem B. -/
theorem group_of_card_at_threshold (F : Type*) [Field F] [NumberField F]
    {C : ℝ} (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hC : 0 ≤ C)
    (hn : threshold F a b C ≤ n) (hu : ∀ i ≤ n, u i ≠ 0)
    (hc : E.card + 2 ≤ n.sqrt)
    (hw : ∀ p j : ℕ, (n : ℝ) + C < p → p ∉ E →
      Witness a b n p j → GoodWeights n p j u) :
    let g := (row a b n u).map (Rat.castHom F)
    Irreducible g ∧ Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g = ⊤) := by
  obtain ⟨hn', hF⟩ := threshold_spec F hb hC hn
  apply group_of_card F h hb hn' hF hu hc
  intro p j hp hout w
  have hreal : (n : ℝ) + ⌊C⌋₊ + 1 ≤ p := by exact_mod_cast hp
  exact hw p j (by linarith [Nat.lt_floor_add_one C]) hout w

end TaylorGalois.Reciprocal
