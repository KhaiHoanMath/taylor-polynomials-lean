import TaylorGalois.FactorialShiftedLargePartBound
import TaylorGalois.FactorialShiftedPrimePartFinite
import TaylorGalois.FactorialShiftedFourBlock
import TaylorGalois.FactorialExceptionalFactors
import TaylorGalois.FactorialLeadingBound
import TaylorGalois.FactorialMittagAlternating
import TaylorGalois.FactorialMittagEven
import TaylorGalois.FactorialSharpPrimeSupply

/-!
# Sharp shifted-family irreducibility and the small-step Galois cutoffs

The local large-prime-power obstruction gives irreducibility outside the
exact odd-part/six-part exceptional set throughout the original numerical
range. Nagura's theorem then discharges the Galois prime window for steps
two and three. The general-step narrow prime window remains a separate
analytic input; no general numerical `N₂` conclusion is asserted here.
-/

noncomputable section
namespace TaylorGalois.Mittag
open Polynomial Nat Central
open scoped Classical

/-- The shift-one large-prime-power obstruction for expanded factor
lengths at least three. Lengths one and two form the exact exceptional
set and are treated separately. -/
theorem second_prime_power_obstruction {N k A : ℕ} (hN : 50 ≤ N)
    (hk : 3 ≤ k) (hk2 : 2*k ≤ N) (hA : 0 < A) (hAN : 4*A ≤ N) :
    ∃ p r, p.Prime ∧ k+1 < p ∧ p^r ∣ N.descFactorial k ∧ ¬p^r ∣ A := by
  by_contra! hlarge
  have hsmall : k ≤ 4 → False := by
    intro hk4
    have hc : k=3 ∨ k=4 := by omega
    rcases hc with rfl | rfl
    · have hd : sixPart (N.descFactorial 3) ∣ A := by
        apply sixPart_dvd_of_prime_powers (Nat.descFactorial_pos.mpr (by omega))
        intro p r hp hp3 hpr
        have hp4 : p ≠ 4 := by intro h; subst p; exact (by decide : ¬Nat.Prime 4) hp
        exact hlarge p r hp (by omega) hpr
      have H := Nat.le_of_dvd hA hd
      have H' := two_mul_sixPart_triple_gt hN
      omega
    · exact shifted_four_block_obstruction hN hA hAN hlarge
  have hred := Factorial.ShiftedLargePart.small_large_part_finite_reduction hN
    (by omega : 0 < k) hk2 hA hAN hlarge
  rcases hred with hlow | ⟨hk300,hN3126⟩
  · exact hsmall hlow
  · exact Factorial.ShiftedPrimePartCertificate.second_finite_prime_part hN hN3126
      (Nat.lt_of_not_ge hsmall) hk300
      (Factorial.ShiftedLargePart.small_large_part_quarter hN hk2 hA hAN hlarge) hA hAN hlarge

/-- Irreducibility at the manuscript's original shifted-family
numerical range, for every bound and every step at least two. -/
theorem second_bounded_irreducible_sharp {m n B : ℕ} {b : ℕ → ℤ}
    (hb : Bounded B b) (hm : 2 ≤ m) (hn : 50 ≤ n) (hBn : 2*B ≤ n)
    (he : ¬exceptional m B n) : Irreducible (sectionPoly m 1 n b) := by
  have hm0 : 0 < m := by omega
  by_contra hi
  have hd := sectionPoly_degree_of_top (m := m) (s := 1) (hb.nonzero n)
  have hf : sectionPoly m 1 n b ≠ 0 := fun h => by simp [h] at hd; omega
  obtain ⟨g,hg,hk,hk2⟩ := exists_small_factor_of_not_irreducible hf (by omega) hi
  rw [hd] at hk2
  have hK := second_factor_expanded_degree_ge_three hm0 (by omega) hb.constant
    (hb.nonzero n) (hb.bound n) he hg hk
  have hnm : n ≤ m*n := Nat.le_mul_of_pos_left n hm0
  have hmn2 : 2*n ≤ m*n := Nat.mul_le_mul_right n hm
  have hN : 50 ≤ m*n+1 := by omega
  have hA4 : 4*(b n).natAbs ≤ m*n+1 := by
    have htop := hb.bound n
    omega
  obtain ⟨p,r,hp,hpk,hpr,ha⟩ := second_prime_power_obstruction hN hK
    (by nlinarith [Nat.mul_le_mul_left m hk2] : 2*(m*g.natDegree) ≤ m*n+1) (Int.natAbs_pos.mpr (hb.nonzero n)) hA4
  exact ha (factor_tail_prime_power_dvd hp hm0 hb.constant (hb.nonzero n) hg hk hpk hpr)

/-- All remaining local Galois hypotheses are explicit; sharp
irreducibility is discharged for arbitrary bounded multiplier rows. -/
theorem second_bounded_alternating_of_prime_sharp (F : Type*) [Field F] [NumberField F]
    {m n B p : ℕ} {b : ℕ → ℤ} (hb : Bounded B b) (hm : 2 ≤ m)
    (hn : 50 ≤ n) (hBn : 2*B ≤ n) (he : ¬exceptional m B n)
    (hp : p.Prime) (hBp : B < p) (hmp : m < p) (hl : n < 2*p)
    (hu : p+3 ≤ n) (hsq : m*n+1 < p^2) (hclose : (2*m-1)*p < m*n)
    (hF : Factorial.baseBound F ≤ n) :
    alt ((sectionPoly m 1 n b).map (algebraMap ℚ F)) ≤
      image ((sectionPoly m 1 n b).map (algebraMap ℚ F)) :=
  second_alternating_field_of_prime F hb hm hp hBp hmp hl hu hsq hclose hF
    (second_bounded_irreducible_sharp hb hm hn hBn he)

/-- The manuscript's complete improved `N₂` range for steps two and
three, with its exact exceptional set and number-field threshold. -/
theorem second_bounded_alternating_small_step_sharp
    (F : Type*) [Field F] [NumberField F] {m n B : ℕ} {b : ℕ → ℤ}
    (hb : Bounded B b) (hm : 2 ≤ m) (hm3 : m ≤ 3) (hn : 50 ≤ n)
    (hmn : 4*m+1 ≤ n) (hBn : 2*B ≤ n) (hF : Factorial.baseBound F ≤ n)
    (he : ¬exceptional m B n) :
    alt ((sectionPoly m 1 n b).map (algebraMap ℚ F)) ≤
      image ((sectionPoly m 1 n b).map (algebraMap ℚ F)) := by
  obtain ⟨p,hp,hBp,hmp,hl,hu,hsq,hclose⟩ := second_small_step_prime hm hm3 hn hmn hBn
  exact second_bounded_alternating_of_prime_sharp F hb hm hn hBn he
    hp hBp hmp hl hu hsq hclose hF

/-- For an even step and unit multipliers there are no exceptions at
this cutoff. This includes the exact step-two conclusion. -/
theorem second_unit_even_irreducible_sharp {m n : ℕ} {b : ℕ → ℤ}
    (hb : Bounded 1 b) (hm : 2 ≤ m) (he : Even m) (hn : 50 ≤ n) :
    Irreducible (sectionPoly m 1 n b) :=
  second_bounded_irreducible_sharp hb hm hn (by omega)
    (even_step_not_exceptional he (by
      have H := Nat.le_mul_of_pos_left n (by omega : 0 < m)
      omega : 8 < m*n))

/-- The complete improved cutoff for the unit-multiplier step-two family
has no arithmetic exceptions. -/
theorem second_step_two_unit_alternating_sharp
    (F : Type*) [Field F] [NumberField F] {n : ℕ} {b : ℕ → ℤ}
    (hb : Bounded 1 b) (hn : 50 ≤ n) (hF : Factorial.baseBound F ≤ n) :
    alt ((sectionPoly 2 1 n b).map (algebraMap ℚ F)) ≤
      image ((sectionPoly 2 1 n b).map (algebraMap ℚ F)) :=
  second_bounded_alternating_small_step_sharp F hb (by decide) (by decide) hn
    (by omega) (by omega) hF
    (even_step_not_exceptional (by decide : Even 2) (by omega : 8 < 2*n))

end TaylorGalois.Mittag
