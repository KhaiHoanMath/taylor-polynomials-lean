import TaylorGalois.WindowBlockStart
import TaylorGalois.PrimeSupplyTrim

/-!
# A large product of primes with odd witness index
-/

namespace TaylorGalois.PrimeSupply
open Nat Finset Reciprocal Filter

variable {a : ℤ} {b C n : ℕ}

/-- The subprogression of odd indices supplies a product beyond the
prescribed margin. Doubling the cutoff in the hypothesis leaves room
for the extra interval of length `n/200`. -/
theorem odd_witnesses_large (h : a.natAbs.Coprime b) (hb : 7 ≤ b)
    (hn : bound a b (2 * C) ≤ n) :
    ∃ S : Finset ℕ, 2 ^ (n / 1024) < ∏ p ∈ S, p ∧
      ∀ p ∈ S, n + C + n / 200 < p ∧ ∃ j : ℕ, Witness a b n p j ∧ Odd j := by
  unfold bound at hn
  obtain ⟨u, d, g, A, z, hu, hu', hnot, hA, hc, hd, hg, ha, hstep, hz, hzd, hbig⟩ :=
    start_two h hb (n := n) (by omega) (by omega)
  let L := (n - u) / 2
  have hl : bound a b (C + n / 200) ≤ n := by unfold bound; omega
  obtain ⟨S, hprod, hS⟩ := spread_product (m := L) (by omega) hl hA hc hd hu (by decide)
    (by unfold L; omega) hg ha hstep hz hzd (progression_lower hA) ∅ (by simp)
  refine ⟨S, ?_, ?_⟩
  · have h₀ := hbig L (by unfold L; omega)
    have h₁ : 2 ^ (809 * n / 500) * 2 ^ (n / 1024) ≤ 2 ^ (163 * n / 100) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.lt_of_mul_lt_mul_left (h₁.trans_lt (h₀.trans_le hprod))
  intro p hp
  obtain ⟨hpl, i, -, -, w⟩ := hS p hp
  refine ⟨by omega, _, w, (Nat.odd_iff.mpr (by omega))⟩

theorem eventually_odd_witnesses_large (h : a.natAbs.Coprime b) (hb : 7 ≤ b) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ, 2 ^ (n / 1024) < ∏ p ∈ S, p ∧
      ∀ p ∈ S, n + C + n / 200 < p ∧ ∃ j : ℕ, Witness a b n p j ∧ Odd j := by
  filter_upwards [eventually_ge_atTop (bound a b (2 * C))] with n hn
  exact odd_witnesses_large h hb hn

end TaylorGalois.PrimeSupply
