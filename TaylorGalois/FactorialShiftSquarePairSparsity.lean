import TaylorGalois.FactorialShiftSquareClassCharacters
import TaylorGalois.FactorialShiftSquareClassGrowth
import TaylorGalois.FactorialShiftCharacterPolylog

/-!
# Square-discriminant pairs cannot have positive density in a common prime window

The local discriminant computation forces the same quadratic residue
tests for every square class attached to the pairs.  Arbitrary-power
character amplification bounds those classes by a fixed logarithmic
power, while the exact fiber estimate forces more classes for a set of
positive density.  Only the stated lower prime count is required.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Mittag
open Finset Filter SquareClassFibers PolylogDominance
open scoped Classical

theorem eventually_square_discriminant_pairs_sparse (s h d B K : ℕ)
    (hs : 0 < s) (hseven : Even s) (hh : 0 < h) :
    ∀ᶠ X : ℕ in atTop, ∀ (S P : Finset ℕ),
      S ⊆ Icc 0 X →
      (∀ p ∈ P, p.Prime ∧ p ≤ B*X) →
      X ≤ K*(Nat.log 2 X+1)*P.card →
      (∀ n ∈ S, ∀ p ∈ P, s < p ∧ p ≤ n+s ∧ n+h+s < 2*p) →
      (∀ n ∈ S, n%4=0 ∧ (n+h)%4=0 ∧
        IsSquare (shiftedExpSection s n).discr ∧
        IsSquare (shiftedExpSection s (n+h)).discr) →
      d*S.card < X := by
  let C := characterClassBound B K h
  filter_upwards [eventually_many_productClasses s h d C (2*h+1) hh,
    eventually_character_classes (2^h) B K h,
    eventually_ge_atTop (s+h)] with X hgrowth hcharacters hX
  intro S P hS hp hprime hw hpair
  let D := productClassFamily s h S
  have hheight : (X+s+h)^h ≤ 2^h*X^h := by
    calc
      _ ≤ (2*X)^h := Nat.pow_le_pow_left (by omega) h
      _ = _ := mul_pow _ _ _
  have hd : ∀ z ∈ D, Squarefree z ∧ z.natAbs ≤ 2^h*X^h := by
    intro z hz
    obtain ⟨hsq,hbd⟩ := productClassFamily_data
      (fun n hn => (mem_Icc.mp (hS hn)).2) z hz
    exact ⟨hsq,hbd.trans hheight⟩
  have hchi : ∀ z ∈ D, ∀ p ∈ P, Sieve.chi z p = 1 :=
    productClassFamily_chi hs hseven (fun p hp' => (hp p hp').1) hw hpair
  have hupper := hcharacters P D hp hd hchi hprime
  rw [show D.card = (S.image (productClass s h)).card from
    card_productClassFamily s h S] at hupper
  by_contra hsmall
  have hlarge : X ≤ d*S.card := by omega
  exact (hgrowth S hS hlarge).not_ge hupper

end TaylorGalois.Mittag
