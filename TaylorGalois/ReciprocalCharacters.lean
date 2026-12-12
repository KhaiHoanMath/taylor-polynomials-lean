import TaylorGalois.ReciprocalSieve
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! # Local quadratic conditions and the character-sum bound -/

namespace TaylorGalois.Reciprocal

open Finset

/-- Only values at primes are used. The extension by zero makes the sums
over an arbitrary finite set well typed. -/
noncomputable def primeSymbol (d : ℤ) (p : ℕ) : ℤ :=
  if h : p.Prime then @legendreSym p ⟨h⟩ d else 0

theorem Witness.symbol_test {a δ d : ℤ} {b n p j t : ℕ} (w : Witness a b n p j)
    (hn : 2 ≤ n)
    (he : δ * discSign n * a * (a + b*(n : ℤ)) = d * (t : ℤ)^2)
    (hloc : ∃ u : ZMod p, u ≠ 0 ∧ (δ : ZMod p) * (edgeClass n j : ZMod p) = u^2) :
    primeSymbol d p = 1 := by
  let : Fact p.Prime := ⟨w.prime⟩
  obtain ⟨u, hu, hlocal⟩ := hloc
  have hb : (b : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact mt Int.natCast_dvd_natCast.mpr w.b_unit
  have h₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (w.local_congruence hn)
  rw [Int.cast_sub, sub_eq_zero] at h₀
  have h₁ := congrArg (fun z : ℤ => (z : ZMod p)) he
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_natCast] at h₀ h₁
  have h₂ : (d : ZMod p) * (t : ZMod p)^2 = ((b : ZMod p)*u)^2 := by
    calc
      _ = (δ : ZMod p) * ((discSign n : ZMod p) * (a : ZMod p) * ((a : ZMod p) + (b : ZMod p) * (n : ZMod p))) := by
        rw [← h₁]; ring
      _ = _ := by rw [← h₀, mul_pow, ← hlocal]; ring
  have h₃ : (d : ZMod p) * (t : ZMod p)^2 ≠ 0 := by
    rw [h₂]; exact pow_ne_zero _ (mul_ne_zero hb hu)
  obtain ⟨hd, ht⟩ := mul_ne_zero_iff.mp h₃
  rw [primeSymbol, dif_pos w.prime]
  apply (legendreSym.eq_one_iff p hd).mpr
  refine ⟨(b : ZMod p) * u / t, ?_⟩
  rw [← pow_two, div_pow, ← h₂, mul_div_cancel_right₀ _ ht]

/-- An explicit quantitative consequence of the local quadratic tests,
conditional only on the local representatives and an upper bound for
the indicated second moment. -/
theorem exception_bound_of_local_tests {δ a : ℤ} {b Y B : ℕ} {S P : Finset ℕ} {D : Finset ℤ}
    {d : ℕ → ℤ} {t : ℕ → ℕ}
    (hδ : δ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hS : ∀ n ∈ S, 2 ≤ n ∧ n ≤ Y)
    (hd : ∀ n ∈ S, d n ≠ 0) (ht : ∀ n ∈ S, 0 < t n)
    (he : ∀ n ∈ S, δ * discSign n * a * (a + b*(n : ℤ)) = d n * (t n : ℤ)^2)
    (hD : ∀ n ∈ S, d n ≠ 1 → d n ∈ D)
    (hloc : ∀ n ∈ S, ∀ p ∈ P, ∃ j, Witness a b n p j ∧
      ∃ u : ZMod p, u ≠ 0 ∧ (δ : ZMod p) * (edgeClass n j : ZMod p) = u^2)
    (hsieve : ∑ z ∈ D, (∑ p ∈ P, primeSymbol z p).natAbs^2 ≤ B) :
    S.card * P.card^2 ≤ (B + P.card^2) * (2 * rootBound δ a b Y) := by
  refine exception_bound hδ ha hb (fun n hn => (hS n hn).2) hd ht he ?_ hsieve
  intro n hn hdn
  refine ⟨hD n hn hdn, ?_⟩
  intro p hp
  obtain ⟨j, w, hw⟩ := hloc n hn p hp
  exact w.symbol_test (hS n hn).1 (he n hn) hw

end TaylorGalois.Reciprocal
