import TaylorGalois.CatalanLocal
import TaylorGalois.CatalanBounds
import TaylorGalois.Primes
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# The global two-block obstruction for Catalan sections

The integer product of the two traces is bounded using the complex roots.
Reduction at three primes in `(n+1,2*n]` then forces two distinct rational
traces, which cannot be exchanged by a ring endomorphism.
-/

namespace TaylorGalois.Catalan

open Polynomial Finset

noncomputable section

variable {ι R : Type*} [Fintype ι] [CommRing R] {n : ℕ}

theorem norm_tr_lt {x y : ι → ℂ} (hn : 1 ≤ n) (hcard : 2 * Fintype.card ι = n)
    (h : Q ℂ n = block x * block y) : ‖tr x‖ < 2 * (n : ℝ) := by
  have hi : (univ : Finset ι).Nonempty := by
    rw [← card_pos, card_univ]
    omega
  calc
    ‖tr x‖ ≤ ∑ i, ‖x i‖ := norm_sum_le _ _
    _ < ∑ _i : ι, (4 : ℝ) := by
      apply Finset.sum_lt_sum_of_nonempty hi
      intro i _
      apply norm_lt_four hn
      rw [Polynomial.IsRoot, h, eval_mul, show (block x).eval (x i) = 0 from root_block x i,
        zero_mul]
    _ = 2 * (n : ℝ) := by
      rw [sum_const, card_univ, nsmul_eq_mul, ← hcard]
      push_cast
      ring

theorem product_bound (φ : R →+* ℂ) (hn : 1 ≤ n) (hcard : 2 * Fintype.card ι = n)
    {x y : ι → R} (h : Q R n = block x * block y)
    {T : ℤ} (hT : (T : R) = tr x * tr y) : T.natAbs < 4 * n^2 := by
  have hm := congrArg (Polynomial.map φ) h
  rw [map_Q, Polynomial.map_mul, map_block, map_block] at hm
  have hx := norm_tr_lt hn hcard hm
  have hy := norm_tr_lt hn hcard (x := φ ∘ y) (y := φ ∘ x) (hm.trans (mul_comm _ _))
  have hp := mul_lt_mul'' hx hy (norm_nonneg _) (norm_nonneg _)
  have ht := congrArg φ hT
  rw [map_intCast, map_mul, map_tr, map_tr] at ht
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_natAbs, Int.cast_abs, ← Complex.norm_intCast, ht,
    norm_mul]
  push_cast
  linarith

variable [CharZero R] [Algebra.IsIntegral ℤ R]

theorem trace_congruence (hn : 24 ≤ n) (hcard : 2 * Fintype.card ι = n)
    {x y : ι → R} (h : Q R n = block x * block y) (inv : Invariants x y)
    {T : ℤ} (hT : (T : R) = tr x * tr y)
    {p : ℕ} (hp : p.Prime) (hl : n+1 < p) (hu : p ≤ 2*n) :
    (p : ℤ) ∣ T + n*(n+1) := by
  let P := Ideal.span ({(p : ℤ)} : Set ℤ)
  let : P.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  obtain ⟨M, hM, hover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := R) P
  let : Field (R ⧸ M) := Ideal.Quotient.field M
  have hpM : (p : R) ∈ M := by
    have hmem : (p : ℤ) ∈ P := Ideal.subset_span (Set.mem_singleton _)
    simpa using (M.mem_of_liesOver P (p : ℤ)).mp hmem
  let : CharP (R ⧸ M) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk M), Ideal.Quotient.eq_zero_iff_mem]
    exact hpM)
  let : Fact p.Prime := ⟨hp⟩
  exact product_dvd (Ideal.Quotient.mk M) hl hu (by omega) hcard h inv hT

/-- The product of two equal-size block traces is forced by the three primes. -/
theorem trace_product (φ : R →+* ℂ) (hn : 24 ≤ n) (hcard : 2 * Fintype.card ι = n)
    {x y : ι → R} (h : Q R n = block x * block y) (inv : Invariants x y)
    {T : ℤ} (hT : (T : R) = tr x * tr y) : tr x * tr y = -(n : R)*(n+1) := by
  obtain ⟨p,q,r,hp,hq,hr,h₁,h₂,h₃,h₄⟩ := TaylorGalois.Primes.three hn
  have hD := fun {v : ℕ} (hv : v.Prime) (hl : n+1 < v) (hu : v ≤ 2*n) ↦
    trace_congruence hn hcard h inv hT hv hl hu
  have ht := force_product hn hp hq hr h₁ h₂ h₃ (product_bound φ (by omega) hcard h hT)
    (hD hp h₁ (by omega)) (hD hq (by omega) (by omega)) (hD hr (by omega) h₄)
  rw [← hT, ht]
  push_cast
  rfl

/-- The two traces would be `n` and `-n-1` in some order. -/
theorem no_exchange [IsDomain R] (φ : R →+* ℂ) (hn : 24 ≤ n) (hcard : 2 * Fintype.card ι = n)
    {x y : ι → R} (h : Q R n = block x * block y) (inv : Invariants x y)
    {T : ℤ} (hT : (T : R) = tr x * tr y) (σ : R →+* R) (hs : σ (tr x) = tr y) : False := by
  have hs' := trace_sum (by omega) h
  have hp := trace_product φ hn hcard h inv hT
  have hd : (tr x - n) * (tr x + n + 1) = 0 := by
    linear_combination tr x * hs' - hp
  have hne : 2 * (n : R) + 1 ≠ 0 := by
    have : ((2*n+1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at this
    exact this
  apply hne
  rcases mul_eq_zero.mp hd with h₁ | h₂
  · have hx := sub_eq_zero.mp h₁
    rw [hx, map_natCast] at hs
    rw [hx, ← hs] at hs'
    linear_combination hs'
  · have hx : tr x = -(n : R) - 1 := by linear_combination h₂
    rw [hx, map_sub, map_neg, map_natCast, map_one] at hs
    rw [hx, ← hs] at hs'
    linear_combination -hs'

end
end TaylorGalois.Catalan
