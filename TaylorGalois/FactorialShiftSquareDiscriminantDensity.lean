import TaylorGalois.FactorialShiftSquarePairSparsity
import TaylorGalois.FactorialShiftPairIntervals
import TaylorGalois.FactorialShiftPairPrimes
import TaylorGalois.FactorialShiftDensityTools

/-!
# Square discriminants in degrees divisible by four have density zero

A set of positive upper density supplies many pairs with one fixed gap.
A finite partition puts many of those pairs in a common multiplicative
interval. The prime number theorem supplies a common prime window, and
the quadratic-character and square-class bounds contradict that density.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Mittag
open Finset Filter Topology Frequency
open scoped Classical

theorem shifted_square_discriminant_zero_four_sparse {s : ℕ}
    (hs : 0 < s) (hseven : Even s) (d : ℕ) (hd : 0 < d) :
    ∀ᶠ X : ℕ in atTop,
      d*((Icc 3 X).filter (fun n => n%4=0 ∧
        IsSquare (shiftedExpSection s n).discr)).card < X := by
  let S := fun X => (Icc 3 X).filter (fun n => n%4=0 ∧
    IsSquare (shiftedExpSection s n).discr)
  have hS : ∀ X, S X ⊆ Icc 0 X := by
    intro X n hn
    have hnX := (mem_Icc.mp (mem_filter.mp hn).1).2
    exact mem_Icc.mpr ⟨Nat.zero_le _,hnX⟩
  by_contra hnot
  have hfreq : ∃ᶠ X : ℕ in atTop, X ≤ d*(S X).card := by
    show ¬ ∀ᶠ X : ℕ in atTop, ¬ X ≤ d*(S X).card
    simpa only [not_le] using hnot
  obtain ⟨h,hh,hfour,hpairs⟩ := ClosePairs.frequently_fixed_four_gap S d hS hd
    (fun X n hn => Nat.dvd_of_mod_eq_zero (mem_filter.mp hn).2.1) hfreq
  have hhpos : 0 < h := (mem_Icc.mp hh).1
  let T := fun X => (S X).filter (fun n => n+h ∈ S X)
  let D := 16*d^2
  have hD : 0 < D := by dsimp [D]; positivity
  have hT : ∀ X, T X ⊆ Icc 0 X := by
    intro X n hn
    exact hS X (mem_filter.mp hn).1
  have hTfreq : ∃ᶠ X : ℕ in atTop, X ≤ D*(T X).card := by
    apply hpairs.mono
    intro X hX
    have ht : X < (T X).card*D := (Nat.div_lt_iff_lt_mul hD).mp hX
    nlinarith
  obtain ⟨j,hj,hblocks⟩ := PairIntervals.frequently_dense_block T D hT hD hTfreq
  have hj2 : 2 ≤ j := (mem_Ico.mp hj).1
  have h8D : 0 < 8*D := by positivity
  obtain ⟨K,hK,hprimes⟩ := PairPrimes.rescaled_supply hj2 h8D
  let E := 32*D^2
  have hE : 0 < E := by dsimp [E]; positivity
  have hsparse := eventually_square_discriminant_pairs_sparse s h E j K hs hseven hhpos
  have hlarge : ∀ᶠ X : ℕ in atTop, 2*(s+h) ≤ X/(8*D) :=
    (PairPrimes.quotient_tendsto h8D).eventually (eventually_ge_atTop _)
  obtain ⟨X,hX,hsp,hprime,hL⟩ :=
    (hblocks.and_eventually (hsparse.and (hprimes.and hlarge))).exists
  let U := PairIntervals.block (T X) X (8*D) j
  let P := PairPrimes.window j (X/(8*D))
  have hUX : U ⊆ Icc 0 X := by
    intro n hn
    exact hT X (mem_filter.mp hn).1
  have hP : ∀ p ∈ P, p.Prime ∧ p ≤ j*X := by
    intro p hp
    obtain ⟨hpp,_,hpu⟩ := PairPrimes.mem_window hj2 hp
    exact ⟨hpp,hpu.trans (Nat.mul_le_mul_left j (Nat.div_le_self X (8*D)))⟩
  have hw : ∀ n ∈ U, ∀ p ∈ P, s<p ∧ p≤n+s ∧ n+h+s<2*p := by
    intro n hn p hp
    obtain ⟨_,hpl,hpu⟩ := PairPrimes.mem_window hj2 hp
    exact PairIntervals.common_prime_window hn hj2 (by omega) hL hpl hpu
  have hpair : ∀ n ∈ U, n%4=0 ∧ (n+h)%4=0 ∧
      IsSquare (shiftedExpSection s n).discr ∧
      IsSquare (shiftedExpSection s (n+h)).discr := by
    intro n hn
    obtain ⟨hnS,hnhS⟩ := mem_filter.mp (mem_filter.mp hn).1
    exact ⟨(mem_filter.mp hnS).2.1,(mem_filter.mp hnhS).2.1,
      (mem_filter.mp hnS).2.2,(mem_filter.mp hnhS).2.2⟩
  have hsmall := hsp U P hUX hP hprime hw hpair
  have hbig : X < U.card*E := (Nat.div_lt_iff_lt_mul hE).mp hX
  nlinarith

/-- For a fixed positive even shift, square discriminants in degrees
divisible by four form a set of natural density zero. -/
theorem shifted_square_discriminant_zero_four_frequency_zero {s : ℕ}
    (hs : 0 < s) (hseven : Even s) :
    Tendsto (freq {n | n%4=0 ∧ IsSquare (shiftedExpSection s n).discr})
      atTop (𝓝 0) := by
  apply DensityTools.frequency_zero_of_reciprocal_count
  intro d hd
  simpa only [Set.mem_setOf_eq] using
    shifted_square_discriminant_zero_four_sparse hs hseven d hd

end TaylorGalois.Mittag
