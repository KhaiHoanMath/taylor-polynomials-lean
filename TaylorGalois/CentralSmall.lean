import TaylorGalois.CentralSign
import TaylorGalois.BinomialIrreducible
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Small Galois groups on the roots of a section

The degree divides the order by transitivity. This suffices for degrees
one and two. For a cubic we also use the sign character. In degree four,
a multiple of three in the group order and trivial sign force A₄.
-/

namespace TaylorGalois.Central

open Polynomial TaylorGalois.Binomial
open scoped Classical

variable {K : Type*} [Field K] {f : K[X]}

/-- The permutation representation on the full root set is faithful. -/
theorem card_image (f : K[X]) : Nat.card (image f) = Nat.card f.Gal := by
  let : Fact ((f.map (algebraMap K f.SplittingField)).Splits) :=
    ⟨SplittingField.splits f⟩
  exact (Nat.card_congr (MonoidHom.ofInjective
    (Gal.galActionHom_injective f f.SplittingField)).toEquiv).symm

/-- Orbit-stabilizer for the transitive action on the roots, with no
primality hypothesis on the degree. -/
theorem natDegree_dvd_card_gal (E : Type*) [Field E] [Algebra K E]
    [Fact ((f.map (algebraMap K E)).Splits)] (hi : Irreducible f) (hs : f.Separable) :
    f.natDegree ∣ Nat.card f.Gal := by
  have h := card_rootSet_eq_natDegree (K := E) hs Fact.out
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (h.symm ▸ hi.natDegree_pos :
    0 < Fintype.card (f.rootSet E))
  let := Gal.galAction_isPretransitive f E hi
  have he := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup f.Gal x)
  rw [Nat.card_prod, MulAction.orbit_eq_univ, Nat.card_univ,
    Nat.card_eq_fintype_card (α := f.rootSet E), h] at he
  exact ⟨_, he.symm⟩

theorem natDegree_dvd_card_image (hi : Irreducible f) (hs : f.Separable) :
    f.natDegree ∣ Nat.card (image f) := by
  let : Fact ((f.map (algebraMap K f.SplittingField)).Splits) :=
    ⟨SplittingField.splits f⟩
  rw [card_image]
  exact natDegree_dvd_card_gal f.SplittingField hi hs

/-- A cubic of nontrivial sign, or any irreducible polynomial of smaller
positive degree, has the full symmetric group. -/
theorem image_eq_top_small (hi : Irreducible f) (hs : f.Separable)
    (hd : f.natDegree ≤ 3) (ho : f.natDegree = 3 → ¬ image f ≤ alt f) :
    image f = ⊤ := by
  have hp := hi.natDegree_pos
  have hdiv := natDegree_dvd_card_image hi hs
  have hc : Nat.card (Equiv.Perm (f.rootSet f.SplittingField)) = f.natDegree.factorial := by
    rw [Nat.card_perm, Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hs
      (SplittingField.splits f)]
  by_cases h3 : f.natDegree = 3
  · have he := (image f).index_mul_card
    rw [hc, h3, show Nat.factorial 3 = 6 by decide] at he
    rw [h3] at hdiv
    obtain ⟨k,hk⟩ := hdiv
    rw [hk, mul_left_comm] at he
    have h2 : (image f).index ∣ 2 := ⟨k, by omega⟩
    rcases Nat.prime_two.eq_one_or_self_of_dvd _ h2 with h | h
    · exact Subgroup.index_eq_one.mp h
    · exact (ho h3 (Equiv.Perm.eq_alternatingGroup_of_index_eq_two h).le).elim
  · apply Subgroup.eq_top_of_le_card
    rw [hc]
    have hd' : f.natDegree.factorial = f.natDegree := by
      rcases show f.natDegree = 1 ∨ f.natDegree = 2 from by omega with h | h <;>
        rw [h] <;> decide
    rw [hd']
    exact Nat.le_of_dvd Nat.card_pos hdiv

/-- A transitive quartic subgroup of A₄ with order divisible by three has
order at least twelve, so it equals A₄. -/
theorem image_eq_alt_four (hi : Irreducible f) (hs : f.Separable)
    (hd : f.natDegree = 4) (ha : image f ≤ alt f) (h3 : 3 ∣ Nat.card f.Gal) :
    image f = alt f := by
  have h4 := natDegree_dvd_card_image hi hs
  rw [hd] at h4
  rw [← card_image] at h3
  have h12 : 12 ∣ Nat.card (image f) :=
    (show Nat.Coprime 3 4 by decide).mul_dvd_of_dvd_of_dvd h3 h4
  have hc := (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  let : Nontrivial (f.rootSet f.SplittingField) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [hc]; decide)
  apply Subgroup.eq_of_le_of_card_ge ha
  rw [alt, nat_card_alternatingGroup, Nat.card_eq_fintype_card, hc]
  exact Nat.le_of_dvd Nat.card_pos h12

/-- Unconditional classification for the first three central sections. -/
theorem central_small {n : ℕ} (hn : 1 ≤ n) (hu : n ≤ 3) :
    image (central ℚ n) = ⊤ := by
  apply image_eq_top_small (central_irreducible hn) (separable_central ℚ n)
  · rwa [natDegree_central]
  · intro he h
    rw [natDegree_central] at he
    have hm := ((sign_iff (n := n) (by omega)).mp h).four_dvd
    omega

theorem central_one : image (central ℚ 1) = ⊤ :=
  central_small (by decide) (by decide)

theorem central_two : image (central ℚ 2) = ⊤ :=
  central_small (by decide) (by decide)

theorem central_three : image (central ℚ 3) = ⊤ :=
  central_small (by decide) (by decide)

theorem central_four (h3 : 3 ∣ Nat.card (central ℚ 4).Gal) :
    image (central ℚ 4) = alt (central ℚ 4) :=
  image_eq_alt_four (central_irreducible (by decide)) (separable_central ℚ 4)
    (natDegree_central ℚ 4) ((sign_iff (by decide)).mpr ⟨1, by decide, by decide⟩) h3

end TaylorGalois.Central
