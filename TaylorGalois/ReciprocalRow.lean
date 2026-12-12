import TaylorGalois.Reciprocal

/-! # Reciprocal sections and the two-prime criterion

This file applies the elementary two-index obstruction to the actual
coefficient rows in Theorem B. A witness prime is allowed to occur at
the last index. This endpoint case matters for small degrees.
-/

open Polynomial Finset
namespace TaylorGalois.Reciprocal

/-- The integer-valued order at a rational prime. -/
noncomputable def pOrder (p : ℕ) [Fact p.Prime] : DiscreteOrder ℚ where
  val := padicValRat p
  mul := padicValRat.mul
  neg := padicValRat.neg
  add := padicValRat.min_le_padicValRat_add

/-- For `s = a / b`, the coefficient of index `i` is
`u i * a / (a + b*i) = u i * s / (s+i)`. -/
noncomputable def row (a : ℤ) (b n : ℕ) (u : ℕ → ℚ) : ℚ[X] :=
  ∑ i ∈ range (n + 1), monomial i (u i * (a : ℚ) / ((a + (b : ℤ) * i : ℤ) : ℚ))

variable {a : ℤ} {b n p q j k : ℕ} {u : ℕ → ℚ}

theorem row_coeff (a : ℤ) (b n : ℕ) (u : ℕ → ℚ) (i : ℕ) :
    (row a b n u).coeff i =
    if i ≤ n then u i * (a : ℚ) / ((a + (b : ℤ) * i : ℤ) : ℚ) else 0 := by
  simp [row, finsetSum_coeff, coeff_monomial, mem_range]

/-- Data from one prime in the selected progression. -/
structure Witness (a : ℤ) (b n p j : ℕ) : Prop where
  prime : p.Prime
  large : n < p
  b_unit : ¬(p : ℤ) ∣ (b : ℤ)
  pos : 0 < j
  le : j ≤ n
  special : ∃ c : ℤ, ¬(p : ℤ) ∣ c ∧ a + (b : ℤ) * j = c * p

namespace Witness

theorem not_dvd (w : Witness a b n p j) {i : ℕ} (hi : i ≤ n) (hne : i ≠ j) :
    ¬(p : ℤ) ∣ a + (b : ℤ) * i := by
  intro h
  obtain ⟨c, _, hc⟩ := w.special
  have h₁ : (p : ℤ) ∣ a + (b : ℤ) * j := hc.symm ▸ dvd_mul_left (p : ℤ) c
  have h₂ : (p : ℤ) ∣ (b : ℤ) * ((i : ℤ) - j) := by
    rw [mul_sub]
    simpa using dvd_sub h h₁
  have h₃ := ((Nat.prime_iff_prime_int.mp w.prime).dvd_or_dvd h₂).resolve_left w.b_unit
  rw [Int.natCast_dvd] at h₃
  have := w.large
  have := w.le
  have := Nat.eq_zero_of_dvd_of_lt h₃ (by omega)
  omega

theorem a_unit (w : Witness a b n p j) : ¬(p : ℤ) ∣ a := by
  simpa using w.not_dvd (Nat.zero_le n) w.pos.ne

theorem denominator_ne (w : Witness a b n p j) {i : ℕ} (hi : i ≤ n) :
    a + (b : ℤ) * i ≠ 0 := by
  by_cases h : i = j
  · obtain ⟨c, hc, e⟩ := w.special
    rw [h, e]
    exact mul_ne_zero (fun h₀ => hc (h₀.symm ▸ dvd_zero _)) (by exact_mod_cast w.prime.ne_zero)
  intro hz
  exact w.not_dvd hi h (by rw [hz]; exact dvd_zero _)

theorem coeff_ne (w : Witness a b n p j) (hu : ∀ i ≤ n, u i ≠ 0)
    {i : ℕ} (hi : i ≤ n) : (row a b n u).coeff i ≠ 0 := by
  have ha : a ≠ 0 := fun hz => w.a_unit (by rw [hz]; exact dvd_zero _)
  rw [row_coeff, if_pos hi]
  exact div_ne_zero (mul_ne_zero (hu i hi) (Int.cast_ne_zero.mpr ha))
    (Int.cast_ne_zero.mpr (w.denominator_ne hi))

theorem degree (w : Witness a b n p j) (hu : ∀ i ≤ n, u i ≠ 0) :
    (row a b n u).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (w.coeff_ne hu le_rfl)
  exact natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => by rw [row_coeff, if_neg hi.not_ge])

theorem coeff_val (w : Witness a b n p j) (hu : ∀ i ≤ n, u i ≠ 0)
    (hv : ∀ i ≤ n, padicValRat p (u i) = 0)
    {i : ℕ} (hi : i ≤ n) :
    padicValRat p ((row a b n u).coeff i) = if i = j then -1 else 0 := by
  let : Fact p.Prime := ⟨w.prime⟩
  have ha : (a : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (fun hz => w.a_unit (by rw [hz]; exact dvd_zero _))
  rw [row_coeff, if_pos hi, padicValRat.div (mul_ne_zero (hu i hi) ha)
    (Int.cast_ne_zero.mpr (w.denominator_ne hi)), padicValRat.mul (hu i hi) ha, hv i hi,
    padicValRat.of_int, padicValInt.eq_zero_of_not_dvd w.a_unit]
  by_cases h : i = j
  · obtain ⟨c, hc, e⟩ := w.special
    have hcn : (c : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr (fun hz => hc (by rw [hz]; exact dvd_zero _))
    rw [if_pos h, h, e, Int.cast_mul, Int.cast_natCast,
      padicValRat.mul hcn (Nat.cast_ne_zero.mpr w.prime.ne_zero),
      padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hc, padicValRat.self w.prime.one_lt]
    simp
  rw [if_neg h, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd (w.not_dvd hi h)]
  simp

theorem twoEdge (w : Witness a b n p j) (hu : ∀ i ≤ n, u i ≠ 0)
    (hv : ∀ i ≤ n, padicValRat p (u i) = 0) :
    TwoEdge (@pOrder p ⟨w.prime⟩) (row a b n u) j := by
  refine ⟨w.coeff_ne hu (Nat.zero_le _), ?_, ?_, w.coeff_ne hu w.le, ?_, ?_⟩
  · exact (w.coeff_val hu hv (Nat.zero_le n)).trans (if_neg w.pos.ne)
  · change padicValRat p (row a b n u).leadingCoeff ≤ 0
    rw [← coeff_natDegree, w.degree hu, w.coeff_val hu hv le_rfl]
    split <;> decide
  · exact (w.coeff_val hu hv w.le).trans (if_pos rfl)
  · intro i hij hi
    have he := le_natDegree_of_ne_zero hi
    rw [w.degree hu] at he
    change 0 ≤ padicValRat p ((row a b n u).coeff i)
    rw [w.coeff_val hu hv he, if_neg hij]

end Witness

/-- Theorem B, irreducibility over ℚ from two specified good primes. -/
theorem row_irreducible (wp : Witness a b n p j) (wq : Witness a b n q k)
    (hne : j ≠ k) (hs : j + k ≠ n) (hu : ∀ i ≤ n, u i ≠ 0)
    (hp : ∀ i ≤ n, padicValRat p (u i) = 0) (hq : ∀ i ≤ n, padicValRat q (u i) = 0) :
    Irreducible (row a b n u) :=
  (wp.twoEdge hu hp).irreducible (wq.twoEdge hu hq) hne (by rwa [wp.degree hu])

end TaylorGalois.Reciprocal
