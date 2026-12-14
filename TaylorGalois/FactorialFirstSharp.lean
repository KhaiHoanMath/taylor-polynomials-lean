import TaylorGalois.FactorialLargePartBound
import TaylorGalois.FactorialPrimePartFinite
import TaylorGalois.FactorialTriplePart
import TaylorGalois.FactorialExceptionalFactors
import TaylorGalois.FactorialLeadingBound
import TaylorGalois.FactorialMittagAlternating

/-!
# The original bounded first Mittag--Leffler numerical range

The prime-power part argument is unconditional. Nagura reduces large
block lengths, the Sylvester--Schur binomial envelope bounds the remaining
endpoint, and a kernel-checked certificate settles the finite rectangle.
Blocks of lengths one, two and three have elementary separate proofs.
This proves the exact manuscript cutoff for every multiplier bound.
-/

noncomputable section
namespace TaylorGalois.Mittag
open Polynomial Nat Central
open scoped Classical

/-- A block ending at `N ≥ 50` cannot have every prime power above its
length dividing a positive multiplier at most half the endpoint. -/
theorem first_prime_power_obstruction {N k A : ℕ} (hN : 50 ≤ N)
    (hk : 0 < k) (hk2 : 2*k ≤ N) (hA : 0 < A) (hAN : 2*A ≤ N) :
    ∃ p r, p.Prime ∧ k < p ∧ p^r ∣ N.descFactorial k ∧ ¬p^r ∣ A := by
  by_contra! hlarge
  have hsmall : k ≤ 3 → False := by
    intro hk3
    have hc : k=1 ∨ k=2 ∨ k=3 := by omega
    rcases hc with rfl | rfl | rfl
    · have hd : N ∣ A := by
        apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
        intro p r hp hpr
        exact hlarge p r hp hp.one_lt (by simpa only [Nat.descFactorial_one] using hpr)
      have H := Nat.le_of_dvd hA hd
      omega
    · have hd : oddPart (N.descFactorial 2) ∣ A :=
        oddPart_dvd_of_prime_powers (Nat.descFactorial_pos.mpr (by omega)) hlarge
      have H := Nat.le_of_dvd hA hd
      have H' := two_mul_oddPart_pair_gt (by omega : 3 ≤ N)
      omega
    · have hd : sixPart (N.descFactorial 3) ∣ A :=
        sixPart_dvd_of_prime_powers (Nat.descFactorial_pos.mpr (by omega)) hlarge
      have H := Nat.le_of_dvd hA hd
      have H' := two_mul_sixPart_triple_gt hN
      omega
  have hred := Factorial.small_large_part_finite_reduction hN hk hk2 hA hAN hlarge
  rcases hred with hlow | ⟨hk300,hN3126⟩
  · exact hsmall hlow
  · exact Factorial.PrimePartCertificate.first_finite_prime_part hN hN3126
      (Nat.lt_of_not_ge hsmall) hk300
      (Factorial.small_large_part_quarter hN hk2 hA hAN hlarge) hA hAN hlarge

/-- An unconditional half-endpoint Schur bound, sufficient for the
paper's entire first-family numerical range. Internal multipliers may
be arbitrary integers, including zero. -/
theorem first_irreducible_of_twice_top_le_expanded_degree {m n : ℕ} {b : ℕ → ℤ}
    (hm : 0 < m) (hN : 50 ≤ m*n) (h0 : (b 0).natAbs=1)
    (hb : b n ≠ 0) (hB : 2*(b n).natAbs ≤ m*n) :
    Irreducible (sectionPoly m 0 n b) := by
  have hn : 0 < n := by nlinarith
  by_contra hi
  have hd := sectionPoly_degree_of_top (m := m) (s := 0) hb
  have hf : sectionPoly m 0 n b ≠ 0 := fun h => by simp [h] at hd; omega
  obtain ⟨g,hg,hk,hk2⟩ := exists_small_factor_of_not_irreducible hf (by omega) hi
  rw [hd] at hk2
  obtain ⟨p,r,hp,hpk,hpr,ha⟩ := first_prime_power_obstruction hN
    (Nat.mul_pos hm hk) (by nlinarith [Nat.mul_le_mul_left m hk2] : 2*(m*g.natDegree) ≤ m*n)
    (Int.natAbs_pos.mpr hb) hB
  apply ha
  exact factor_tail_prime_power_dvd hp hm h0 hb hg hk
    (by simpa only [Nat.add_zero] using hpk)
    (by simpa only [Nat.add_zero] using hpr)

/-- Irreducibility at the original first-family cutoff for every bound. -/
theorem first_bounded_irreducible_sharp {m n B : ℕ} {b : ℕ → ℤ}
    (hb : Bounded B b) (hm : 0 < m) (hn : 50 ≤ n) (hBn : 2*B ≤ n) :
    Irreducible (sectionPoly m 0 n b) := by
  have hnm : n ≤ m*n := Nat.le_mul_of_pos_left n hm
  exact first_irreducible_of_twice_top_le_expanded_degree hm (hn.trans hnm)
    hb.constant (hb.nonzero n) ((Nat.mul_le_mul_left 2 (hb.bound n)).trans (hBn.trans hnm))

/-- The manuscript's full original `N₁` range, with arbitrary bounded
integer multipliers and the exact degree-or-ramification field bound. -/
theorem first_bounded_alternating_sharp (F : Type*) [Field F] [NumberField F]
    {m n B : ℕ} {b : ℕ → ℤ} (hb : Bounded B b) (hm : 0 < m)
    (hn : 50 ≤ n) (hmn : 4*m ≤ n) (hBn : 2*B ≤ n)
    (hF : Factorial.baseBound F ≤ n) :
    alt ((sectionPoly m 0 n b).map (algebraMap ℚ F)) ≤
      image ((sectionPoly m 0 n b).map (algebraMap ℚ F)) :=
  first_alternating_field F hb hm hn hmn hBn hF (first_bounded_irreducible_sharp hb hm hn hBn)

end TaylorGalois.Mittag
