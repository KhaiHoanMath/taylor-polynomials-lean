import TaylorGalois.FactorialSecondSharp

/-!
# Shifted sections of step at least three: no exceptional degrees

The sharp shifted prime-power obstruction applies to every expanded factor
of degree at least three.  A positive-degree factor of a section of step
`m ≥ 3` always has expanded degree at least three.  Thus the arithmetic
exceptional set from the general shifted Schur theorem can be omitted in
this range.  The irreducibility theorem below only constrains the constant
and leading integer multipliers; internal multipliers may be arbitrary,
including zero.

For step three the proved Nagura prime window also applies, so alternating
containment over a number field holds at the exact small-step manuscript
cutoff, in every degree there.  For larger steps the last theorem keeps the
prime-window inequalities visible; it does not assert the unresolved
general numerical Dusart onset.
-/

noncomputable section
namespace TaylorGalois.Mittag
open Polynomial Nat Central
open scoped Classical

/-- The shifted irreducibility criterion with only the actual leading
multiplier in its bound and exceptional set. This also permits step one;
internal integer multipliers need not be nonzero or bounded. -/
theorem second_irreducible_of_four_top_le_expanded_degree
    {m n : ℕ} {b : ℕ → ℤ} (hm : 0 < m) (hN : 50 ≤ m*n+1)
    (h0 : (b 0).natAbs = 1) (hb : b n ≠ 0)
    (hB : 4*(b n).natAbs ≤ m*n+1) (he : ¬ exceptional m (b n).natAbs n) :
    Irreducible (sectionPoly m 1 n b) := by
  have hn : 0 < n := by
    by_contra! h
    have : n = 0 := by omega
    simp [this] at hN
  by_contra hi
  have hd := sectionPoly_degree_of_top (m := m) (s := 1) hb
  have hf : sectionPoly m 1 n b ≠ 0 := fun h => by simp [h] at hd; omega
  obtain ⟨g, hg, hk, hk2⟩ := exists_small_factor_of_not_irreducible hf (by omega) hi
  rw [hd] at hk2
  have hK := second_factor_expanded_degree_ge_three hm hn h0 hb le_rfl he hg hk
  obtain ⟨p, r, hp, hpk, hpr, ha⟩ := second_prime_power_obstruction hN hK
    (by nlinarith [Nat.mul_le_mul_left m hk2] : 2*(m*g.natDegree) ≤ m*n+1)
    (Int.natAbs_pos.mpr hb) hB
  exact ha (factor_tail_prime_power_dvd hp hm h0 hb hg hk hpk hpr)

/-- For step at least three, the sharp shifted Schur argument has no
exceptional-degree condition. Only the two end multipliers are restricted. -/
theorem second_irreducible_of_step_ge_three {m n : ℕ} {b : ℕ → ℤ}
    (hm : 3 ≤ m) (hN : 50 ≤ m*n+1) (h0 : (b 0).natAbs = 1)
    (hb : b n ≠ 0) (hB : 4*(b n).natAbs ≤ m*n+1) :
    Irreducible (sectionPoly m 1 n b) := by
  have hm0 : 0 < m := by omega
  have hn : 0 < n := by
    by_contra! h
    have : n = 0 := by omega
    simp [this] at hN
  by_contra hi
  have hd := sectionPoly_degree_of_top (m := m) (s := 1) hb
  have hf : sectionPoly m 1 n b ≠ 0 := fun h => by simp [h] at hd; omega
  obtain ⟨g, hg, hk, hk2⟩ := exists_small_factor_of_not_irreducible hf (by omega) hi
  rw [hd] at hk2
  have hK : 3 ≤ m*g.natDegree := hm.trans (Nat.le_mul_of_pos_right m hk)
  obtain ⟨p, r, hp, hpk, hpr, ha⟩ := second_prime_power_obstruction hN hK
    (by nlinarith [Nat.mul_le_mul_left m hk2] : 2*(m*g.natDegree) ≤ m*n+1)
    (Int.natAbs_pos.mpr hb) hB
  exact ha (factor_tail_prime_power_dvd hp hm0 h0 hb hg hk hpk hpr)

/-- Every bounded shifted section of step at least three is irreducible
at `n ≥ max(50,2B)`, including degrees in the manuscript's exceptional set. -/
theorem second_bounded_irreducible_step_ge_three_sharp
    {m n B : ℕ} {b : ℕ → ℤ} (hb : Bounded B b) (hm : 3 ≤ m)
    (hn : 50 ≤ n) (hBn : 2*B ≤ n) :
    Irreducible (sectionPoly m 1 n b) := by
  have hnm : n ≤ m*n := Nat.le_mul_of_pos_left n (by omega)
  have hmn2 : 2*n ≤ m*n := Nat.mul_le_mul_right n (by omega : 2 ≤ m)
  apply second_irreducible_of_step_ge_three hm (by omega) hb.constant (hb.nonzero n)
  have htop := hb.bound n
  omega

/-- The exact small-step cutoff for step three has no exceptional degrees.
The group is the actual action on the roots over the stated number field. -/
theorem second_step_three_alternating_sharp
    (F : Type*) [Field F] [NumberField F] {n B : ℕ} {b : ℕ → ℤ}
    (hb : Bounded B b) (hn : 50 ≤ n) (hBn : 2*B ≤ n)
    (hF : Factorial.baseBound F ≤ n) :
    alt ((sectionPoly 3 1 n b).map (algebraMap ℚ F)) ≤
      image ((sectionPoly 3 1 n b).map (algebraMap ℚ F)) := by
  obtain ⟨p, hp, hBp, hmp, hl, hu, hsq, hclose⟩ :=
    second_small_step_prime (m := 3) (by decide) (by decide) hn (by omega) hBn
  exact second_alternating_field_of_prime F hb (by decide) hp hBp hmp hl hu hsq hclose hF
    (second_bounded_irreducible_step_ge_three_sharp hb (by decide) hn hBn)

/-- For all larger steps, sharp irreducibility removes the exceptional-set
premise from the existing actual-Galois prime-window implication. -/
theorem second_alternating_of_prime_step_ge_three_sharp
    (F : Type*) [Field F] [NumberField F] {m n B p : ℕ} {b : ℕ → ℤ}
    (hb : Bounded B b) (hm : 3 ≤ m) (hn : 50 ≤ n) (hBn : 2*B ≤ n)
    (hp : p.Prime) (hBp : B < p) (hmp : m < p) (hl : n < 2*p)
    (hu : p+3 ≤ n) (hsq : m*n+1 < p^2) (hclose : (2*m-1)*p < m*n)
    (hF : Factorial.baseBound F ≤ n) :
    alt ((sectionPoly m 1 n b).map (algebraMap ℚ F)) ≤
      image ((sectionPoly m 1 n b).map (algebraMap ℚ F)) :=
  second_alternating_field_of_prime F hb (by omega) hp hBp hmp hl hu hsq hclose hF
    (second_bounded_irreducible_step_ge_three_sharp hb hm hn hBn)

end TaylorGalois.Mittag
