import TaylorGalois.ReciprocalNumberField
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Polynomial weights

One only needs unit multipliers at the constant, top and distinguished
indices. The other multipliers may be nonunits. At most d large primes
can divide a nonzero leading weight bounded by n^(d+1).
-/

namespace TaylorGalois.Reciprocal
open Finset NumberField IsDedekindDomain

variable {n p q j k b : ℕ} {a : ℤ} {u : ℕ → ℚ}

/-- The number of primes beyond n lost to the top coefficient. -/
theorem lost_primes {d m : ℕ} (hm : m ≠ 0) (hbound : m ≤ n^(d+1))
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ n < p) :
    (P.filter (fun p => p ∣ m)).card ≤ d := by
  let E := P.filter (fun p => p ∣ m)
  have hw : ∀ p ∈ E, p.Prime ∧ n < p ∧ p ∣ m := by
    intro p hp
    obtain ⟨hp₁, hp₂⟩ := mem_filter.mp hp
    exact ⟨(hP p hp₁).1, (hP p hp₁).2, hp₂⟩
  have hd : (∏ p ∈ E, p) ∣ m := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hp q hq hpq
      apply Nat.coprime_iff_isRelPrime.mp
      apply (hw p hp).1.coprime_iff_not_dvd.mpr
      intro h
      exact hpq (((hw q hq).1.dvd_iff_eq (hw p hp).1.ne_one).mp h).symm
    · exact fun p hp => (hw p hp).2.2
  have h₁ : (n+1)^E.card ≤ ∏ p ∈ E, p := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (hw p hp).2.1)
  change E.card ≤ d
  by_contra! he
  have h₂ := Nat.pow_le_pow_right (Nat.succ_pos n) he
  have h₃ := Nat.pow_lt_pow_left (Nat.lt_succ_self n) (Nat.succ_ne_zero d)
  exact h₃.not_ge (h₂.trans (h₁.trans ((Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd).trans hbound)))

/-- The coefficient calculation when the multiplier is merely integral. -/
theorem Witness.coeff_integral (w : Witness a b n p j)
    (hu : ∀ i ≤ n, u i ≠ 0) {i : ℕ} (hi : i ≤ n) (hij : i ≠ j)
    (hv : 0 ≤ padicValRat p (u i)) : 0 ≤ padicValRat p ((row a b n u).coeff i) := by
  let : Fact p.Prime := ⟨w.prime⟩
  have ha : (a : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (fun hz => w.a_unit (by rw [hz]; exact dvd_zero _))
  rw [row_coeff, if_pos hi, padicValRat.div (mul_ne_zero (hu i hi) ha)
    (Int.cast_ne_zero.mpr (w.denominator_ne hi)), padicValRat.mul (hu i hi) ha,
    padicValRat.of_int, padicValInt.eq_zero_of_not_dvd w.a_unit,
    padicValRat.of_int, padicValInt.eq_zero_of_not_dvd (w.not_dvd hi hij)]
  simpa using hv

/-- Integrality of all multipliers plus three unit tests is sufficient. -/
structure GoodWeights (n p j : ℕ) (u : ℕ → ℚ) : Prop where
  integral : ∀ i ≤ n, 0 ≤ padicValRat p (u i)
  unit : ∀ i, i = 0 ∨ i = j ∨ i = n → padicValRat p (u i) = 0

theorem Witness.twoEdge_weights (w : Witness a b n p j)
    (hu : ∀ i ≤ n, u i ≠ 0) (hv : GoodWeights n p j u) :
    TwoEdge (@pOrder p ⟨w.prime⟩) (row a b n u) j := by
  have hval : ∀ i ≤ n, (i = 0 ∨ i = j ∨ i = n) →
      padicValRat p ((row a b n u).coeff i) = if i = j then -1 else 0 := by
    intro i hi h
    let v : ℕ → ℚ := fun _ => u i
    have h₀ : ∀ r ≤ n, v r ≠ 0 := fun _ _ => hu i hi
    have h₁ : ∀ r ≤ n, padicValRat p (v r) = 0 := fun _ _ => hv.unit i h
    have e := w.coeff_val h₀ h₁ hi
    rw [row_coeff] at e ⊢
    exact e
  refine ⟨w.coeff_ne hu (Nat.zero_le _), ?_, ?_, w.coeff_ne hu w.le, ?_, ?_⟩
  · exact (hval 0 (Nat.zero_le n) (Or.inl rfl)).trans (if_neg w.pos.ne)
  · change padicValRat p (row a b n u).leadingCoeff ≤ 0
    rw [← Polynomial.coeff_natDegree, w.degree hu, hval n le_rfl (Or.inr (Or.inr rfl))]
    split <;> decide
  · exact (hval j w.le (Or.inr (Or.inl rfl))).trans (if_pos rfl)
  · intro i hij hi
    have he := Polynomial.le_natDegree_of_ne_zero hi
    rw [w.degree hu] at he
    exact w.coeff_integral hu he hij (hv.integral i he)

theorem weighted_irreducible (K : Type*) [Field K] [NumberField K]
    (wp : Witness a b n p j) (wq : Witness a b n q k) (hne : j ≠ k) (hs : j + k ≠ n)
    (hK : UnramifiedAbove K n) (hu : ∀ i ≤ n, u i ≠ 0)
    (hp : GoodWeights n p j u) (hq : GoodWeights n q k u) :
    Irreducible ((row a b n u).map (Rat.castHom K)) := by
  obtain ⟨v, hv⟩ := exists_order K wp.prime (hK p wp.prime wp.large)
  obtain ⟨w, hw⟩ := exists_order K wq.prime (hK q wq.prime wq.large)
  exact ((wp.twoEdge_weights hu hp).baseChange hv).irreducible
    ((wq.twoEdge_weights hu hq).baseChange hw) hne (by
      rwa [Polynomial.natDegree_map_eq_of_injective (Rat.castHom K).injective, wp.degree hu])

end TaylorGalois.Reciprocal
