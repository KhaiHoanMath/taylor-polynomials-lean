import TaylorGalois.FactorialSchur
import TaylorGalois.FactorialMittagAlternating
import TaylorGalois.SylvesterSchur.SylvesterSchur
import Mathlib.Algebra.Polynomial.Expand
import TaylorGalois.TwoMeans

/-! # Complete first Mittag--Leffler family with unit multipliers -/

noncomputable section
namespace TaylorGalois.Mittag
open Polynomial Central Filter Topology Frequency
open scoped Classical

variable {m n : ℕ} {b : ℕ → ℤ}

/-- Every positive-degree first Mittag--Leffler section with unit integer
multipliers is irreducible, for every positive step. The proof applies
Schur's support-valuation argument to its expansion by `X^m`. -/
theorem first_unit_irreducible_all_steps (hb : Bounded 1 b) (hm : 0 < m) (hn : 0 < n) :
    Irreducible (sectionPoly m 0 n b) := by
  apply of_irreducible_expand hm.ne'
  apply Factorial.irreducible_of_support_valuations Nat.exists_prime_gt_and_dvd_ascFactorial
  · rw [natDegree_expand,sectionPoly_degree hb.nonzero]
    exact Nat.mul_pos hn hm
  · rw [coeff_expand hm,if_pos (dvd_zero _),Nat.zero_div]
    exact sectionPoly_coeff_ne hb.nonzero (Nat.zero_le _)
  · intro p hp j hj
    let : Fact p.Prime := ⟨hp⟩
    rw [coeff_expand hm] at hj ⊢
    split_ifs with hd
    · rw [sectionPoly_coeff] at hj ⊢
      split_ifs with hjn
      · rw [Nat.add_zero,Nat.mul_div_cancel' hd]
        rw [padicValRat.div (by exact_mod_cast hb.nonzero (j/m))
          (by exact_mod_cast Nat.factorial_ne_zero j),padicValRat.of_nat]
        rcases hb.one_signs (j/m) with he | he <;> simp [he,padicValRat.neg]
      · exact (hj (by simp [hd,hjn])).elim
    · exact (hj (by simp [hd])).elim

/-- The first Mittag--Leffler proposition for unit multipliers, with its
full explicit number-field threshold and no irreducibility hypothesis. -/
theorem first_unit_alternating_all_steps (F : Type*) [Field F] [NumberField F]
    (hb : Bounded 1 b) (hm : 0 < m) (hn : 50 ≤ n) (hmn : 4*m ≤ n)
    (hF : Factorial.baseBound F ≤ n) :
    alt ((sectionPoly m 0 n b).map (algebraMap ℚ F)) ≤
      image ((sectionPoly m 0 n b).map (algebraMap ℚ F)) :=
  first_alternating_field F hb hm hn hmn (by omega) hF
    (first_unit_irreducible_all_steps hb hm (by omega))

/-- The other Galois label eventually disappears in the first unit-multiplier
family, uniformly for choices of signs that may change between rows. -/
theorem first_unit_eventually_not_other (F : Type*) [Field F] [NumberField F]
    (hm : 0 < m) (b : ℕ → ℕ → ℤ) (hb : ∀ n, Bounded 1 (b n)) :
    ∀ᶠ n : ℕ in atTop, n ∉ Means.O (fun n =>
      (sectionPoly m 0 n (b n)).map (algebraMap ℚ F)) := by
  filter_upwards [eventually_ge_atTop 50,eventually_ge_atTop (4*m),
    eventually_ge_atTop (Factorial.baseBound F)] with n hn hmn hF
  have hi := first_unit_irreducible_all_steps (hb n) hm (by omega : 0 < n)
  have ha := first_unit_alternating_all_steps F (hb n) hm hn hmn hF
  let f := (sectionPoly m 0 n (b n)).map (algebraMap ℚ F)
  have hs : f.Separable := hi.separable.map
  have hd : 0 < f.natDegree := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ F).injective,sectionPoly_degree (hb n).nonzero]
    omega
  let : Fact ((f.map (algebraMap F f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  have H := Sign.galois_image_of_alternating_containment (E := f.SplittingField) f hs hd ha
  change ¬¬(Means.symmetric f ∨ Means.alternating f)
  apply not_not.mpr
  by_cases he : IsSquare f.discr
  · exact Or.inr ⟨hs,H.1 he⟩
  · exact Or.inl ⟨hs,H.2 he⟩

/-- Natural density zero of the other label for the complete first family
with unit multipliers, over every fixed number field. -/
theorem first_unit_other_frequency_zero (F : Type*) [Field F] [NumberField F]
    (hm : 0 < m) (b : ℕ → ℕ → ℤ) (hb : ∀ n, Bounded 1 (b n)) :
    Tendsto (freq (Means.O (fun n =>
      (sectionPoly m 0 n (b n)).map (algebraMap ℚ F)))) atTop (𝓝 0) := by
  have H := tendsto_freq_sub_of_eventuallyEq (T := ∅) (show
      ∀ᶠ n : ℕ in atTop, n ∈ Means.O (fun n =>
        (sectionPoly m 0 n (b n)).map (algebraMap ℚ F)) ↔ n ∈ (∅ : Set ℕ) by
    filter_upwards [first_unit_eventually_not_other F hm b hb] with n hn
    simp [hn])
  have hz : freq (∅ : Set ℕ)=fun _ => (0 : ℝ) := by
    funext N
    simp [freq,mean,digit]
  simpa only [hz,sub_zero] using H

end TaylorGalois.Mittag
