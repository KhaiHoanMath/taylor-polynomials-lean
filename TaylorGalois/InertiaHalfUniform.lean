import TaylorGalois.InertiaHalfTwentyFour
import TaylorGalois.InertiaTwelveFinish
import TaylorGalois.InertiaHalf

/-!
# Uniform half-integral sections over number fields

In degrees 10, 12 and 24 the short-support and Sylow arguments complete
the proof using the inertia types alone. Thus the uniform theorem needs
no classification of primitive groups. The unweighted sextic is handled
separately in the unweighted corollary.
-/

open Polynomial Equiv Equiv.Perm MulAction
open scoped Classical

namespace TaylorGalois.Reciprocal.Half

open Central Inertia PrimeSupply

variable {F : Type*} [Field F] [NumberField F] {n j : ℕ} {u : ℕ → ℚ}

private theorem one_fixed (hf : UnramifiedAbove F (j+1)) (h : Admissible (j+1) u)
    (hp : (2*j+1).Prime) (hj : 2 ≤ j) :
    ∃ σ ∈ image (sectionF F (j+1) u), σ.cycleType = {j} := by
  obtain ⟨σ,hσ,he⟩ := section_cycles hf h (by omega) hp (by omega) (by omega)
  exact ⟨σ,hσ,by simpa [part,show 1 < j by omega] using he⟩

private theorem alternating_small (hf : UnramifiedAbove F n) (h : Admissible n u)
    (hn : n = 10 ∨ n = 12 ∨ n = 24) :
    alt (sectionF F n u) ≤ image (sectionF F n u) := by
  let f := sectionF F n u
  let : Fact ((f.map (algebraMap F f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  have hi : Irreducible f := section_irreducible (by omega) hf h
  have : IsPretransitive (image f) (f.rootSet f.SplittingField) :=
    gal_range_pretransitive (E := f.SplittingField) f hi
  have hc : Nat.card (f.rootSet f.SplittingField) = n := by
    rw [Nat.card_eq_fintype_card,card_rootSet_eq_natDegree hi.separable (SplittingField.splits f)]
    exact section_degree F h
  rcases hn with rfl|rfl|rfl
  · exact Short.ten (G:=image f) hc (one_fixed (j:=9) hf h (by decide) (by decide))
      (section_cycles (j:=6) hf h (by decide) (by decide) (by decide) (by decide))
  · exact Twelve.twelve (G:=image f) hc (one_fixed (j:=11) hf h (by decide) (by decide))
      (section_cycles (j:=9) hf h (by decide) (by decide) (by decide) (by decide))
      (section_cycles (j:=6) hf h (by decide) (by decide) (by decide) (by decide))
  · exact Short.twentyfour (G:=image f) hc (one_fixed (j:=23) hf h (by decide) (by decide))
      (section_cycles (j:=14) hf h (by decide) (by decide) (by decide) (by decide))
      (section_cycles (j:=21) hf h (by decide) (by decide) (by decide) (by decide))

theorem alternating (hn : 1 ≤ n) (hf : UnramifiedAbove F n) (h : Admissible n u)
    (hne : n ≠ 6) : alt (sectionF F n u) ≤ image (sectionF F n u) := by
  by_cases he : n = 10 ∨ n = 12 ∨ n = 24
  · exact alternating_small hf h he
  exact alternating_regular hn hf h (by omega)

/-- The full uniform half-integral proposition of §4.7. -/
theorem uniform (F : Type*) [Field F] [NumberField F] (hn : ramificationBound F ≤ n)
    (hu : ∀ i ≤ n, u i ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → n < p → ∀ i ≤ n, padicValRat p (u i) = 0) :
    let f := (row 1 2 n u).map (Rat.castHom F)
    Irreducible f ∧ (n ≠ 6 → alt f ≤ image f) ∧ (Odd n → image f = ⊤) := by
  have h₁ := (ramificationBound_spec F).1.trans hn
  have hf : UnramifiedAbove F n :=
    fun p hp hl => (ramificationBound_spec F).2 p hp (hn.trans_lt hl)
  have h : Admissible n u := ⟨hu,hv⟩
  exact ⟨section_irreducible h₁ hf h,alternating h₁ hf h,symmetric_odd hf h⟩

/-- Bounded integral weights and an arbitrary nonnegative integral factorial exponent. -/
theorem factorial (F : Type*) [Field F] [NumberField F] (v : ℕ → ℤ) (B r : ℕ)
    (hv : ∀ i ≤ n, v i ≠ 0 ∧ (v i).natAbs ≤ B)
    (hn : max 7 (max B (ramificationBound F)) ≤ n) :
    let f := (row 1 2 n (fun i => (v i : ℚ) / (i.factorial : ℚ)^r)).map (Rat.castHom F)
    Irreducible f ∧ alt f ≤ image f ∧ (Odd n → image f = ⊤) := by
  simp only [max_le_iff] at hn
  let u := fun i : ℕ => (v i : ℚ) / (i.factorial : ℚ)^r
  have hu (i : ℕ) (hi : i ≤ n) : u i ≠ 0 :=
    div_ne_zero (Int.cast_ne_zero.mpr (hv i hi).1)
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr i.factorial_ne_zero))
  have hval (p : ℕ) (hp : p.Prime) (hl : n < p) (i : ℕ) (hi : i ≤ n) :
      padicValRat p (u i) = 0 := by
    have : Fact p.Prime := ⟨hp⟩
    have hd : ¬ (p : ℤ) ∣ v i := by
      rw [Int.natCast_dvd]
      exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (hv i hi).1) ((hv i hi).2.trans_lt (by omega))
    have hdf : ¬p ∣ i.factorial := mt hp.dvd_factorial.mp (by omega)
    unfold u
    rw [padicValRat.div (Int.cast_ne_zero.mpr (hv i hi).1)
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr i.factorial_ne_zero)),
      padicValRat.of_int,padicValInt.eq_zero_of_not_dvd hd,padicValRat.pow,
      padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hdf]
    simp
  obtain ⟨hi,ha,ho⟩ := uniform F hn.2.2 hu hval
  exact ⟨hi,ha (by omega),ho⟩

end TaylorGalois.Reciprocal.Half
