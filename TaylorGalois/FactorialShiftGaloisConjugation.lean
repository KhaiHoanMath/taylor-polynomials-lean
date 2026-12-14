import TaylorGalois.FactorialShiftGaloisReal
import TaylorGalois.GaloisSign
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Complex conjugation for every shifted exponential section

For a separable degree-n section, conjugation has exactly `n - n % 2`
points in its support. Its sign is therefore `(-1)^(n/2)`. In degrees
two or three modulo four, this is an actual odd Galois permutation.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Mittag
open Polynomial Equiv Equiv.Perm
open scoped Classical
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

theorem shiftedExpSection_real_card_le (s n : ℕ) :
    Fintype.card ((shiftedExpSection s n).rootSet ℝ) ≤ n % 2 := by
  have he : Fintype.card ((shiftedExpSection s n).rootSet ℝ) =
      (shiftedExpReal s n).roots.toFinset.card := by
    simp [rootSet_def, aroots_def, shiftedExpReal]
  rw [he]
  rcases Nat.even_or_odd n with hn | hn
  · rw [shiftedExpReal_roots_even s hn]
    simp
  · have hm : n % 2 = 1 := Nat.odd_iff.mp hn
    rw [hm]
    exact (Multiset.toFinset_card_le _).trans (shiftedExpReal_roots_odd_le s hn)

def shiftedConjugation (s n : ℕ) : Perm ((shiftedExpSection s n).rootSet ℂ) :=
  Gal.galActionHom (shiftedExpSection s n) ℂ
    (Gal.restrict (shiftedExpSection s n) ℂ (Complex.conjAe.restrictScalars ℚ))

theorem shiftedConjugation_sq (s n : ℕ) : (shiftedConjugation s n)^2 = 1 := by
  unfold shiftedConjugation
  rw [← map_pow, ← map_pow,
    show (Complex.conjAe.restrictScalars ℚ)^2 = 1 from AlgEquiv.ext Complex.conj_conj,
    map_one, map_one]

theorem shiftedConjugation_support_card (s n : ℕ)
    (hsep : (shiftedExpSection s n).Separable) :
    (shiftedConjugation s n).support.card = n - n % 2 := by
  have hcard : Fintype.card ((shiftedExpSection s n).rootSet ℂ) = n :=
    (card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)).trans
      (sectionPoly_degree_of_top (by norm_num))
  have h := Gal.card_complex_roots_eq_card_real_add_card_not_gal_inv
    (shiftedExpSection s n)
  simp only [Set.toFinset_card] at h
  change Fintype.card ((shiftedExpSection s n).rootSet ℂ) =
    Fintype.card ((shiftedExpSection s n).rootSet ℝ) +
      (shiftedConjugation s n).support.card at h
  rw [hcard] at h
  have he := two_dvd_card_support (shiftedConjugation_sq s n)
  have hb := shiftedExpSection_real_card_le s n
  omega

theorem shiftedExpSection_real_card (s n : ℕ)
    (hsep : (shiftedExpSection s n).Separable) :
    Fintype.card ((shiftedExpSection s n).rootSet ℝ) = n % 2 := by
  have hcard : Fintype.card ((shiftedExpSection s n).rootSet ℂ) = n :=
    (card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)).trans
      (sectionPoly_degree_of_top (by norm_num))
  have h := Gal.card_complex_roots_eq_card_real_add_card_not_gal_inv
    (shiftedExpSection s n)
  simp only [Set.toFinset_card] at h
  change Fintype.card ((shiftedExpSection s n).rootSet ℂ) =
    Fintype.card ((shiftedExpSection s n).rootSet ℝ) +
      (shiftedConjugation s n).support.card at h
  rw [hcard,shiftedConjugation_support_card s n hsep] at h
  omega

theorem shiftedConjugation_sign (s n : ℕ)
    (hsep : (shiftedExpSection s n).Separable) :
    sign (shiftedConjugation s n) = (-1 : ℤˣ)^(n/2) := by
  rw [sign_of_pow_two_eq_one (shiftedConjugation_sq s n), card_fixedPoints,
    sum_cycleType, Nat.sub_sub_self (Finset.card_le_univ _),
    shiftedConjugation_support_card s n hsep]
  congr 1
  omega

theorem shifted_discr_nonsquare_of_two_three_mod_four (s : ℕ) {n : ℕ}
    (hn : n % 4 = 2 ∨ n % 4 = 3)
    (hsep : (shiftedExpSection s n).Separable) :
    ¬ IsSquare (shiftedExpSection s n).discr := by
  have hdeg : 0 < (shiftedExpSection s n).natDegree := by
    rw [show (shiftedExpSection s n).natDegree = n from
      sectionPoly_degree_of_top (by norm_num)]
    omega
  intro hsquare
  have ha := (Sign.square_discr_iff_gal_le_alternating_of_splits
    (E := ℂ) (shiftedExpSection s n) hsep hdeg).mp hsquare
  have hmem : shiftedConjugation s n ∈
      (Gal.galActionHom (shiftedExpSection s n) ℂ).range := ⟨_,rfl⟩
  have hone := mem_alternatingGroup.mp (ha hmem)
  rw [shiftedConjugation_sign s n hsep] at hone
  have hodd : Odd (n/2) := Nat.odd_iff.mpr (by omega)
  rw [hodd.neg_one_pow] at hone
  exact (by decide : (-1 : ℤˣ) ≠ 1) hone

end TaylorGalois.Mittag
