import TaylorGalois.FactorialShiftSquareClassCount
import TaylorGalois.FactorialShiftDiscriminantScaling
import TaylorGalois.CountFieldCorr

/-!
# Quadratic characters of the actual consecutive-product square classes

The character attached to a squarefree representative has value one at
every admissible test prime of a square-discriminant pair.  This supplies
the arithmetic input to the elementary character amplifier, using the
existing integer-valued Jacobi characters.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Mittag.SquareClassFibers
open Finset
open scoped Classical

theorem representative_squarefree (N : ℕ) : Squarefree (representative N) := by
  obtain ⟨_,_,h⟩ := representative_spec N
  exact h

/-- Removing a square factor preserves a Legendre-symbol value of one. -/
theorem representative_legendre_eq_one {p N : ℕ} [Fact p.Prime]
    (hN : legendreSym p (N : ℤ) = 1) :
    legendreSym p (representative N : ℤ) = 1 := by
  obtain ⟨b,hb,_⟩ := representative_spec N
  have hn0 : (N : ZMod p) ≠ 0 := by
    intro hz
    have he := (legendreSym.eq_zero_iff p (N : ℤ)).mpr (by simpa using hz)
    rw [hN] at he
    norm_num at he
  have hb0 : ((b : ℤ) : ZMod p) ≠ 0 := by
    intro hz
    have he := congrArg (fun n : ℕ => (n : ZMod p)) hb
    push_cast at he
    have hz' : (b : ZMod p) = 0 := by simpa using hz
    rw [hz', zero_pow (by decide : 2 ≠ 0), zero_mul] at he
    exact hn0 he.symm
  have hb' : (b : ℤ)^2 * (representative N : ℤ) = (N : ℤ) := by
    exact_mod_cast hb
  rw [←hb', legendreSym.mul, legendreSym.sq_one' p hb0, one_mul] at hN
  exact hN

theorem productClass_squarefree (s h n : ℕ) : Squarefree (productClass s h n) :=
  representative_squarefree _

/-- The actual section-discriminant pair forces value one for the
integer-valued quadratic character of its square class. -/
theorem productClass_chi_of_square_discriminant_pair {p s n h : ℕ}
    [Fact p.Prime] (hs : 0 < s) (hseven : Even s) (hsp : s < p)
    (hpn : p ≤ n+s) (hnp : n+h+s < 2*p)
    (hn : n%4=0) (hnh : (n+h)%4=0)
    (hD : IsSquare (shiftedExpSection s n).discr)
    (hDh : IsSquare (shiftedExpSection s (n+h)).discr) :
    Sieve.chi (productClass s h n : ℤ) p = 1 := by
  have htwo : 2 ≤ s := by obtain ⟨a,ha⟩ := hseven; omega
  have ho : Odd p := (Fact.out : p.Prime).eq_two_or_odd'.resolve_left (by omega)
  rw [Sieve.chi_prime (Fact.out : p.Prime) ho, Reciprocal.primeSymbol,
    dif_pos (Fact.out : p.Prime)]
  exact representative_legendre_eq_one
    (shifted_section_square_discriminant_pair_legendre hs hseven hsp hpn hnp
      hn hnh hD hDh)

/-- The finite family used by the character amplifier. -/
def productClassFamily (s h : ℕ) (S : Finset ℕ) : Finset ℤ :=
  (S.image (productClass s h)).image (fun D : ℕ => (D : ℤ))

theorem card_productClassFamily (s h : ℕ) (S : Finset ℕ) :
    (productClassFamily s h S).card = (S.image (productClass s h)).card := by
  apply Finset.card_image_iff.mpr
  intro a _ b _ hab
  exact Int.ofNat_inj.mp hab

theorem productClassFamily_data {s h X : ℕ} {S : Finset ℕ}
    (hS : ∀ n ∈ S, n ≤ X) :
    ∀ D ∈ productClassFamily s h S,
      Squarefree D ∧ D.natAbs ≤ (X+s+h)^h := by
  intro D hD
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hD
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hd
  constructor
  · apply Int.squarefree_natAbs.mp
    simpa only [Int.natAbs_natCast] using productClass_squarefree s h n
  · simpa using productClass_le (s:=s) (h:=h) (hS n hn)

theorem productClassFamily_chi {s h : ℕ} {S P : Finset ℕ}
    (hs : 0 < s) (hseven : Even s)
    (hp : ∀ p ∈ P, p.Prime)
    (hw : ∀ n ∈ S, ∀ p ∈ P, s < p ∧ p ≤ n+s ∧ n+h+s < 2*p)
    (hS : ∀ n ∈ S, n%4=0 ∧ (n+h)%4=0 ∧
      IsSquare (shiftedExpSection s n).discr ∧
      IsSquare (shiftedExpSection s (n+h)).discr) :
    ∀ D ∈ productClassFamily s h S, ∀ p ∈ P, Sieve.chi D p = 1 := by
  intro D hD p hp'
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hD
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hd
  let : Fact p.Prime := ⟨hp p hp'⟩
  obtain ⟨hsp,hpn,hnp⟩ := hw n hn p hp'
  obtain ⟨hmod,hmod',hsq,hsq'⟩ := hS n hn
  exact productClass_chi_of_square_discriminant_pair hs hseven hsp hpn hnp
    hmod hmod' hsq hsq'

end TaylorGalois.Mittag.SquareClassFibers
