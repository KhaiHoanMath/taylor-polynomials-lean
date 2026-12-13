import TaylorGalois.CountFieldCorr
import Mathlib.Data.ZMod.Units

/-!
# Descent of the quadratic character in Corollary 4.10

Use a common period divisible by both the progression modulus and
the Jacobi period. The test at one lower-half unit, namely 1, forces
the character to be constant on each fiber. Even residues for an odd
modulus must be evaluated by lifting, since the original function
vanishes at even integers.
-/

namespace TaylorGalois.Extremal
open Sieve

/-- A multiple of both the progression modulus and the Jacobi period. -/
def period (q : ℕ) (d : ℤ) : ℕ := q * (4 * d.natAbs)

/-- All reduced lifts of all the lower-half progression tests succeed. -/
def CompleteTest (q h : ℕ) (d : ℤ) : Prop :=
  ∀ u : ℕ, 0 < u → 2*u < q → u.Coprime q →
    ∀ t : ℕ, t.Coprime (period q d) → u*t ≡ h [MOD q] → chi d t = 1

variable {q h x y m : ℕ} {d e : ℤ}

/-- A unit always lifts to a unit at a multiple of its modulus. -/
theorem lift_unit (hm : 0 < m) (hqm : q ∣ m) (hx : x.Coprime q) :
    ∃ t : ℕ, t.Coprime m ∧ t ≡ x [MOD q] := by
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨t,ht⟩ := ZMod.unitsMap_surjective hqm (ZMod.unitOfCoprime x hx)
  refine ⟨_,ZMod.val_coe_unit_coprime t,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [← ZMod.cast_eq_val, ← ZMod.unitsMap_val hqm, ht, ZMod.coe_unitOfCoprime]

theorem period_pos (hq : 3 ≤ q) (hd : Squarefree d) : 0 < period q d :=
  Nat.mul_pos (by omega) (Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hd.ne_zero))

private theorem quotient (hq : 3 ≤ q) (hd : Squarefree d)
    (hh : h.Coprime q) (hx : x.Coprime q) :
    ∃ t : ℕ, t.Coprime (period q d) ∧ x*t ≡ h [MOD q] := by
  let : NeZero q := ⟨by omega⟩
  let z := (ZMod.unitOfCoprime x hx)⁻¹ * ZMod.unitOfCoprime h hh
  obtain ⟨t,ht,hm⟩ := lift_unit (period_pos hq hd) (dvd_mul_right _ _)
    (ZMod.val_coe_unit_coprime z)
  refine ⟨t,ht,(hm.mul_left x).trans ((ZMod.natCast_eq_natCast_iff _ _ _).mp ?_)⟩
  rw [Nat.cast_mul,ZMod.natCast_zmod_val]
  have hs : ZMod.unitOfCoprime x hx * z = ZMod.unitOfCoprime h hh := by
    simp [z]
  simpa only [Units.val_mul,ZMod.coe_unitOfCoprime] using congrArg Units.val hs

theorem chi_sign (h : x.Coprime (4*d.natAbs)) : chi d x = 1 ∨ chi d x = -1 := by
  have ho := Nat.coprime_two_right.mp (h.of_dvd_right
    (dvd_trans (by decide : 2 ∣ 4) (dvd_mul_right _ _)))
  rw [chi, if_pos ho]
  apply jacobiSym.eq_one_or_neg_one
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
  exact (h.of_dvd_right (dvd_mul_left _ _)).symm

/-- Descend to a multiplicative function on representatives modulo q. -/
theorem CompleteTest.descend (hq : 3 ≤ q) (hd : Squarefree d) (hh : h.Coprime q)
    (test : CompleteTest q h d) :
    ∃ ψ : ℕ → ℤ,
      (∀ i j : ℕ, i.Coprime q → j.Coprime q → ψ (i*j) = ψ i * ψ j) ∧
      (∀ i j : ℕ, i.Coprime q → i ≡ j [MOD q] → ψ i = ψ j) ∧
      (∀ u : ℕ, 0 < u → 2*u < q → u.Coprime q → ψ u = 1) ∧
      ψ h = 1 ∧
      (∀ i : ℕ, i.Coprime (period q d) → ψ i = chi d i) := by
  have hdv : q ∣ period q d := dvd_mul_right _ _
  have one (a : ℕ) (ha : a.Coprime (period q d)) (he : a ≡ h [MOD q]) :
      chi d a = 1 :=
    test 1 (by decide) (by omega) (Nat.coprime_one_left _) a ha (by simpa)
  have same (i j : ℕ) (hi : i.Coprime (period q d))
      (hj : j.Coprime (period q d)) (hij : i ≡ j [MOD q]) : chi d i = chi d j := by
    obtain ⟨v,hv,hiv⟩ := quotient hq hd hh (hi.of_dvd_right hdv)
    have h₁ := one _ (hi.mul_left hv) hiv
    have h₂ := one _ (hj.mul_left hv) ((hij.symm.mul_right v).trans hiv)
    rw [chi_mul] at h₁ h₂
    exact mul_right_cancel₀ (right_ne_zero_of_mul (h₁.symm ▸ one_ne_zero)) (h₁.trans h₂.symm)
  have lifts (i : ℕ) :
      ∃ t : ℕ, i.Coprime q → t.Coprime (period q d) ∧ t ≡ i [MOD q] := by
    by_cases hi : i.Coprime q
    · obtain ⟨t,ht⟩ := lift_unit (period_pos hq hd) hdv hi
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose f hf using lifts
  refine ⟨fun i => chi d (f i),?_,?_,?_,one _ (hf h hh).1 (hf h hh).2,?_⟩
  · intro i j hi hj
    rw [← chi_mul]
    exact same _ _ (hf _ (hi.mul_left hj)).1 ((hf _ hi).1.mul_left (hf _ hj).1)
      ((hf _ (hi.mul_left hj)).2.trans ((hf _ hi).2.mul (hf _ hj).2).symm)
  · intro i j hi hij
    have hj : j.Coprime q := hij.gcd_eq.symm.trans hi
    exact same _ _ (hf _ hi).1 (hf _ hj).1
      ((hf _ hi).2.trans (hij.trans (hf _ hj).2.symm))
  · intro u hu hlt huc
    obtain ⟨v,hv,huv⟩ := quotient hq hd hh huc
    have hprod := one _ ((hf _ huc).1.mul_left hv) (((hf _ huc).2.mul_right v).trans huv)
    rwa [chi_mul, test u hu hlt huc v hv huv,mul_one] at hprod
  · intro i hi
    exact same _ _ (hf _ (hi.of_dvd_right hdv)).1 hi (hf _ (hi.of_dvd_right hdv)).2

/-- Distinct signed squarefree numerators remain distinguishable after
restricting the domain to integers also prime to any given modulus. -/
theorem eq_of_equal_on (hq : 3 ≤ q) (hd : Squarefree d) (he : Squarefree e)
    (hh : ∀ i : ℕ, i.Coprime (period q d) → i.Coprime (period q e) →
      (chi d i = 1 ↔ chi e i = 1)) : d = e := by
  by_contra hne
  obtain ⟨a,ha⟩ := negative_of_ne hd he hne
  have hc : a.Coprime (4*(d*e).natAbs) := by
    have ho : Odd a := by
      by_contra h
      rw [chi, if_neg h] at ha
      contradiction
    have hd' : (d*e).gcd a = 1 := by
      by_contra h
      rw [chi, if_pos ho, jacobiSym.eq_zero_iff.mpr ⟨ho.pos.ne',h⟩] at ha
      contradiction
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast] at hd'
    have h₂ := Nat.coprime_two_right.mpr ho
    exact (h₂.mul_right h₂).mul_right (show (d*e).natAbs.Coprime a from hd').symm
  have hm : 0 < period q (d*e) := Nat.mul_pos (by omega)
    (Nat.mul_pos (by decide) (Int.natAbs_pos.mpr (mul_ne_zero hd.ne_zero he.ne_zero)))
  obtain ⟨t,ht,hat⟩ := lift_unit hm (dvd_mul_left _ q) hc
  have hneg := (chi_congr hat).trans ha
  rw [chi_mul_left] at hneg
  unfold period at ht
  rw [Int.natAbs_mul] at ht
  have htd : t.Coprime (period q d) :=
    ht.of_dvd_right (Nat.mul_dvd_mul_left q (Nat.mul_dvd_mul_left 4 (dvd_mul_right d.natAbs e.natAbs)))
  have hte : t.Coprime (period q e) :=
    ht.of_dvd_right (Nat.mul_dvd_mul_left q (Nat.mul_dvd_mul_left 4 (dvd_mul_left e.natAbs d.natAbs)))
  have hi := hh t htd hte
  rcases chi_sign (htd.of_dvd_right (dvd_mul_left _ q)) with h|h
  · rw [h,hi.mp h] at hneg
    contradiction
  · have h' := (chi_sign (hte.of_dvd_right (dvd_mul_left _ q))).resolve_left
      (fun hx => by have := hi.mpr hx; omega)
    rw [h,h'] at hneg
    contradiction

end TaylorGalois.Extremal
