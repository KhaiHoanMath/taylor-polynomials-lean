import TaylorGalois.FactorialShiftDiscriminantPrime
import TaylorGalois.FactorialShiftGaloisParity

/-!
# Symmetric shifted sections in all three nonzero degree classes

For every fixed positive shift, irreducible sections in degrees not
congruent to zero modulo four eventually have their full symmetric
Galois group. The new `1 mod 4` case uses the actual local discriminant
calculation; the `2,3 mod 4` cases use complex conjugation.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Mittag
open Polynomial Central Filter Topology Frequency
open scoped Classical

/-- Alternating containment transfers to the monic integral normalization
 as well as back from it. -/
theorem shifted_integral_alternating_of_section {s n : ℕ}
    (hsep : (shiftedExpSection s n).Separable) (hn : 5 ≤ n)
    (ha : alt (shiftedExpSection s n) ≤ image (shiftedExpSection s n)) :
    alt ((shiftedExpIntegral s n).map (Int.castRingHom ℚ)) ≤
      image ((shiftedExpIntegral s n).map (Int.castRingHom ℚ)) := by
  have hd : (shiftedExpSection s n).natDegree=n :=
    sectionPoly_degree_of_top (by norm_num)
  have hsep' : ((shiftedExpIntegral s n).map (Int.castRingHom ℚ)).Separable := by
    rw [shiftedExpIntegral_map_rat]
    exact Separable.unit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr
      (by exact_mod_cast Nat.factorial_ne_zero (n+s)))) hsep
  apply (Transfer.alt_iff _ hsep' (by rw [shiftedExpIntegral_map_natDegree]; exact hn)).mpr
  have hh := (Transfer.alt_iff _ hsep (by omega)).mp ha
  rw [hd] at hh
  simpa only [shiftedExpIntegral_map_natDegree,shifted_integral_galois_order] using hh

/-- Positive even shifts: every sufficiently large irreducible section
 in degree one modulo four has full symmetric Galois group. -/
theorem shifted_eventually_symmetric_one_mod_four_of_even {s : ℕ}
    (hs : 0 < s) (hseven : Even s) :
    ∀ᶠ n : ℕ in atTop, n%4=1 → Irreducible (shiftedExpSection s n) →
      Means.symmetric (shiftedExpSection s n) := by
  filter_upwards [shifted_eventually_alternating_of_irreducible hs,
    shifted_eventually_integral_discr_nonsquare_one_mod_four hs hseven,
    eventually_ge_atTop 5] with n ha hD hn hmod hi
  let P := (shiftedExpIntegral s n).map (Int.castRingHom ℚ)
  letI : Fact ((P.map (algebraMap ℚ P.SplittingField)).Splits) :=
    ⟨SplittingField.splits P⟩
  have hi' : Irreducible P := (shifted_integral_irreducible_iff s n).mpr hi
  have hd : 0 < P.natDegree := by
    rw [show P.natDegree=n from shiftedExpIntegral_map_natDegree ℚ s n]
    omega
  have htop : image P=⊤ :=
    (Sign.galois_image_of_alternating_containment (E:=P.SplittingField)
      P hi'.separable hd (shifted_integral_alternating_of_section hi.separable hn (ha hi))).2
      (hD hmod)
  exact ⟨hi.separable,shifted_symmetric_of_integral hi.separable htop⟩

/-- Every positive shift, including the even shifts, has full symmetry
 in every sufficiently large irreducible degree not divisible by four. -/
theorem shifted_eventually_symmetric_of_nonzero_mod_four {s : ℕ} (hs : 0 < s) :
    ∀ᶠ n : ℕ in atTop, n%4≠0 → Irreducible (shiftedExpSection s n) →
      Means.symmetric (shiftedExpSection s n) := by
  rcases Nat.even_or_odd s with heven | hodd
  · filter_upwards [shifted_eventually_symmetric_one_mod_four_of_even hs heven,
      shifted_eventually_symmetric_of_degree_mod_four hs] with n h₁ h₂ hn hi
    by_cases hn1 : n%4=1
    · exact h₁ hn1 hi
    · exact h₂ (by omega) hi
  · filter_upwards [shifted_eventually_symmetric_of_irreducible hodd] with n hn _ hi
    exact hn hi

end TaylorGalois.Mittag
