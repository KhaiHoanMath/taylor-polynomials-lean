import TaylorGalois.BinomialDiscriminant
import TaylorGalois.CentralArithmetic
import TaylorGalois.GaloisSign
import TaylorGalois.Primes
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The central-binomial sign character

The sign character is determined unconditionally in every degree n ≥ 2.
The classification as alternating or symmetric then requires just the
lower bound on the Galois image. In particular the exceptional-degree
count for *trivial sign* does not depend on that lower bound.
-/

namespace TaylorGalois.Central
open Polynomial TaylorGalois.Binomial Finset

private theorem val_one {n p : ℕ} (hp : p.Prime) (hl : n < p) (hu : p ≤ 2*n) :
    padicValRat p (n.centralBinom : ℚ) = 1 := by
  rw [padicValRat.of_nat, ← Nat.factorization_def _ hp]
  norm_cast
  apply Nat.le_antisymm
  · exact Nat.factorization_choose_le_one (by nlinarith [hp.two_le])
  · apply hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero n)
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact hp.dvd_choose_add (by omega) (by omega) (by omega)

/-- An independent odd-degree calculation from the discriminant identity.
A Bertrand prime has valuation one in the central binomial coefficient. -/
theorem odd_nonsquare {n : ℕ} (hn : 2 ≤ n) (ho : Odd n) :
    ¬ IsSquare (central ℚ n).discr := by
  obtain ⟨p,hp,hl,hu⟩ := Nat.bertrand n (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : padicValRat p 2 = 0 := by
    have hh : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa [padicValNat.eq_zero_of_not_dvd hh] using
      (padicValRat.of_nat (p := p) (n := 2))
  have hp4 : padicValRat p 4 = 0 := by
    rw [show (4:ℚ) = 2 * 2 by norm_num, padicValRat.mul (by norm_num) (by norm_num), hp2]
    decide
  have hc : (n.centralBinom : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero n)
  rw [central_eq_scaled, discr_scaled (admissible_half ℚ) (by norm_num) hn,
    ← centralBinom_eq_b]
  rintro ⟨z,hz⟩
  have hz0 : z ≠ 0 := by
    intro he
    rw [he,mul_zero] at hz
    exact (by positivity : (-1:ℚ)^(n*(n-1)/2) * (1/2) * (1/2+n)^(n-1) *
      4^n * (n.centralBinom : ℚ)^(n-2) ≠ 0) hz
  apply_fun padicValRat p at hz
  rw [padicValRat.mul (by positivity) (pow_ne_zero _ hc),
    padicValRat.mul (by positivity) (by positivity),
    padicValRat.mul (by positivity) (by positivity),
    padicValRat.mul (by positivity) (by positivity),
    padicValRat.mul hz0 hz0, padicValRat.div (by norm_num) (by norm_num)] at hz
  simp only [padicValRat.pow, padicValRat.neg, padicValRat.one, hp2, hp4,
    val_one hp hl hu, mul_zero, mul_one, sub_zero, add_zero, zero_add] at hz
  obtain ⟨r,hr⟩ := ho
  have h : ((n-1 : ℕ) : ℤ) = 2*(r:ℤ) := by omega
  rw [h,mul_assoc] at hz
  omega

/-- The exact square criterion in every degree at least two. -/
theorem isSquare_iff {n : ℕ} (hn : 2 ≤ n) :
    IsSquare (central ℚ n).discr ↔ Exceptional n := by
  rcases Nat.even_or_odd n with he | ho
  · exact (isSquare_discr_central_iff ℚ hn he).trans (signed_square_iff (by omega))
  · exact iff_of_false (odd_nonsquare hn ho) (fun h => (Nat.not_even_iff_odd.mpr ho) h.even)

open scoped Classical
noncomputable section

/-- Actual permutation image of the splitting-field group, using its own roots. -/
def image {K : Type*} [Field K] (f : K[X]) :
    Subgroup (Equiv.Perm (f.rootSet f.SplittingField)) :=
  let : Fact ((f.map (algebraMap K f.SplittingField)).Splits) :=
    ⟨SplittingField.splits f⟩
  (Gal.galActionHom f f.SplittingField).range

abbrev alt {K : Type*} [Field K] (f : K[X]) :=
  alternatingGroup (f.rootSet f.SplittingField)

theorem image_le_alt_iff {K : Type*} [Field K] [CharZero K]
    (f : K[X]) (hs : f.Separable) (hn : 0 < f.natDegree) :
    image f ≤ alt f ↔ IsSquare f.discr := by
  let : Fact ((f.map (algebraMap K f.SplittingField)).Splits) :=
    ⟨SplittingField.splits f⟩
  exact (TaylorGalois.Sign.square_discr_iff_gal_le_alternating_of_splits
    (E := f.SplittingField) f hs hn).symm

/-- The sign is trivial precisely at the exceptional parameters.
This equivalence is unconditional, including the reverse implication. -/
theorem sign_iff {n : ℕ} (hn : 2 ≤ n) :
    image (central ℚ n) ≤ alt (central ℚ n) ↔ Exceptional n :=
  (image_le_alt_iff _ (separable_central ℚ n)
    (by rw [natDegree_central]; omega)).trans (isSquare_iff hn)

/-- Count the actual degrees where the sign character is trivial. -/
theorem count_sign (X : ℕ) :
    ((Icc 3 X).filter (fun n => image (central ℚ n) ≤ alt (central ℚ n))).card =
      (Nat.sqrt (2*X+1) - 1)/2 := by
  rw [← count X]
  congr 1
  refine filter_congr (fun n hn => sign_iff ?_)
  exact le_trans (by decide : 2 ≤ 3) (mem_Icc.mp hn).1

/-- With the alternating lower bound, the two cases of Theorem D follow. -/
theorem classification {n : ℕ} (hn : 2 ≤ n)
    (ha : alt (central ℚ n) ≤ image (central ℚ n)) :
    (Exceptional n → image (central ℚ n) = alt (central ℚ n)) ∧
    (¬ Exceptional n → image (central ℚ n) = ⊤) := by
  let f := central ℚ n
  let : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) :=
    ⟨SplittingField.splits f⟩
  have h := TaylorGalois.Sign.galois_image_of_alternating_containment
    (E := f.SplittingField) f (separable_central ℚ n)
    (by unfold f; rw [natDegree_central]; omega) ha
  exact ⟨fun he => h.1 ((isSquare_iff hn).mpr he),
    fun he => h.2 (fun hd => he ((isSquare_iff hn).mp hd))⟩

/-- Even-degree group test of Theorem C in the actual ground field. -/
theorem binomial_classification (K : Type*) [Field K] [CharZero K] {a : ℤ} {d n : ℕ}
    (hd : d ≠ 0) (hnd : ¬(d : ℤ) ∣ a) (hn : 2 ≤ n) (he : Even n)
    (ha : alt (B ((a : K)/d) n) ≤ image (B ((a : K)/d) n)) :
    let f := B ((a : K)/d) n
    let D := (-1 : K)^(n/2) * a * ((a : K) + d * (n : K))
    (IsSquare D → image f = alt f) ∧ (¬IsSquare D → image f = ⊤) := by
  let f := B ((a : K)/d) n
  let : Fact ((f.map (algebraMap K f.SplittingField)).Splits) :=
    ⟨SplittingField.splits f⟩
  have hs := admissible_rat K hd hnd
  have e := isSquare_discr_rat_iff K hd hnd hn he
  have h := TaylorGalois.Sign.galois_image_of_alternating_containment
    (E := f.SplittingField) f (separable_B hs n)
    (by unfold f; rw [natDegree_B hs]; omega) ha
  exact ⟨fun ht => h.1 (e.mpr ht), fun ht => h.2 (fun h' => ht (e.mp h'))⟩

end
end TaylorGalois.Central
