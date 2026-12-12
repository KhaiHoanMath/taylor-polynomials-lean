import TaylorGalois.BinomialDiscriminant
import TaylorGalois.Primes
import TaylorGalois.ReciprocalPlaces

/-!
# Odd-degree discriminant over a number field

The Bertrand prime contributes an odd order at any unramified prime above it.
-/

namespace TaylorGalois.Central
open Polynomial TaylorGalois.Binomial

private theorem central_val_one {n p : ℕ} (hp : p.Prime) (hl : n < p) (hu : p ≤ 2*n) :
    padicValRat p (n.centralBinom : ℚ) = 1 := by
  rw [padicValRat.of_nat, ← Nat.factorization_def _ hp]
  norm_cast
  apply Nat.le_antisymm
  · exact Nat.factorization_choose_le_one (by nlinarith [hp.two_le])
  · apply hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero n)
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact hp.dvd_choose_add (by omega) (by omega) (by omega)

/-- For odd degrees beyond all ramified primes, the central-binomial
discriminant is a nonsquare in the ground number field. -/
theorem odd_nonsquare_field (K : Type*) [Field K] [NumberField K] {n : ℕ}
    (hn : 2 ≤ n) (ho : Odd n) (hu : Reciprocal.UnramifiedAbove K n) :
    ¬ IsSquare (central K n).discr := by
  obtain ⟨p,hp,hl,hp'⟩ := Nat.bertrand n (by omega)
  obtain ⟨v,hv⟩ := Reciprocal.exists_order K hp (hu p hp hl)
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : padicValRat p 2 = 0 := by
    have hh : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa [padicValNat.eq_zero_of_not_dvd hh] using
      (padicValRat.of_nat (p := p) (n := 2))
  have hp4 : padicValRat p 4 = 0 := by
    rw [show (4:ℚ) = 2 * 2 by norm_num, padicValRat.mul (by norm_num) (by norm_num), hp2]
    decide
  have hc : (n.centralBinom : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero n)
  let d := (-1:ℚ)^(n*(n-1)/2) * (1/2) * (1/2+n)^(n-1) *
    4^n * (n.centralBinom : ℚ)^(n-2)
  have hd : d ≠ 0 := by unfold d; positivity
  have hdK : (central K n).discr = (d : K) := by
    rw [central_eq_scaled, discr_scaled (admissible_half K) (by norm_num) hn,
      ← centralBinom_eq_b]
    unfold d
    push_cast
    rfl
  rw [hdK]
  rintro ⟨z, hz⟩
  have hz0 : z ≠ 0 := by
    intro he
    rw [he,mul_zero] at hz
    exact (Rat.cast_ne_zero.mpr hd) hz
  apply_fun v.val at hz
  rw [hv d hd, v.mul hz0 hz0] at hz
  unfold d at hz
  rw [padicValRat.mul (by positivity) (pow_ne_zero _ hc),
    padicValRat.mul (by positivity) (by positivity),
    padicValRat.mul (by positivity) (by positivity),
    padicValRat.mul (by positivity) (by positivity),
    padicValRat.div (by norm_num) (by norm_num)] at hz
  simp only [padicValRat.pow, padicValRat.neg, padicValRat.one, hp2, hp4,
    central_val_one hp hl hp', mul_zero, mul_one, sub_zero, add_zero, zero_add] at hz
  obtain ⟨r,hr⟩ := ho
  have h : ((n-1 : ℕ) : ℤ) = 2*(r:ℤ) := by omega
  rw [h,mul_assoc] at hz
  omega

end TaylorGalois.Central
