import TaylorGalois.FactorialGeneralDensity
import TaylorGalois.FactorialSecondPrimeSupply
import TaylorGalois.FactorialMittagAlternating
import TaylorGalois.TwoMeans

/-!
# The complete second-family other-frequency limit

Density-one rational irreducibility and the eventual narrow prime window
give alternating containment outside a density-zero set, over every fixed
number field. The bound and coefficient choices are fixed before the
degree tends to infinity; the choices may vary independently between rows.
-/

noncomputable section
namespace TaylorGalois.Mittag
open Polynomial Finset Filter Topology Frequency Central
open scoped Classical

variable {m B : ℕ}

theorem second_eventually_alternating_of_irreducible (F : Type*) [Field F] [NumberField F]
    (hm : 2 ≤ m) (b : ℕ → ℕ → ℤ) (hb : ∀ n, Bounded B (b n)) :
    ∀ᶠ n : ℕ in atTop, Irreducible (sectionPoly m 1 n (b n)) →
      alt ((sectionPoly m 1 n (b n)).map (algebraMap ℚ F)) ≤
        image ((sectionPoly m 1 n (b n)).map (algebraMap ℚ F)) := by
  filter_upwards [eventually_second_prime_window (B := B) hm,
    eventually_ge_atTop (Factorial.baseBound F)] with n hn hF hi
  obtain ⟨p,hp,hBp,hmp,hl,hu,hsq,hclose⟩ := hn
  exact second_alternating_field_of_prime F (hb n) hm hp hBp hmp hl hu hsq hclose hF hi

/-- The other Galois label has natural density zero for the full second
Mittag--Leffler family, every fixed bound and every fixed number field.
No irreducibility, exceptional-degree, or prime-window assumption remains. -/
theorem second_bounded_other_frequency_zero (F : Type*) [Field F] [NumberField F]
    (hm : 2 ≤ m) (b : ℕ → ℕ → ℤ) (hb : ∀ n, Bounded B (b n)) :
    Tendsto (freq (Means.O (fun n =>
      (sectionPoly m 1 n (b n)).map (algebraMap ℚ F)))) atTop (𝓝 0) := by
  have hm0 : 0 < m := by omega
  apply Factorial.frequency_zero_of_eventually_affine_smooth (m := m) (s := 1)
    (K := m*(4*(1+B)+300)+1+B+1) hm0
  filter_upwards [second_eventually_alternating_of_irreducible F hm b hb,
    general_reducible_eventually_bounded_factor (s := 1) hm0 b
      (fun n => (hb n).constant) (fun n => (hb n).nonzero n) (fun n => (hb n).bound n),
    eventually_gt_atTop 0] with n hAlt hfac hn ho
  have hirr : ¬Irreducible (sectionPoly m 1 n (b n)) := by
    intro hi
    have ha := hAlt hi
    let f := (sectionPoly m 1 n (b n)).map (algebraMap ℚ F)
    have hs : f.Separable := hi.separable.map
    have hd : 0 < f.natDegree := by
      rw [natDegree_map_eq_of_injective (algebraMap ℚ F).injective,sectionPoly_degree (hb n).nonzero]
      exact hn
    let : Fact ((f.map (algebraMap F f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
    have H := Sign.galois_image_of_alternating_containment (E := f.SplittingField) f hs hd ha
    change ¬(Means.symmetric f ∨ Means.alternating f) at ho
    apply ho
    by_cases he : IsSquare f.discr
    · exact Or.inr ⟨hs,H.1 he⟩
    · exact Or.inl ⟨hs,H.2 he⟩
  obtain ⟨g,hg,hk,hM⟩ := hfac hirr
  exact bounded_factor_affine_smooth hm0 (hb n).constant ((hb n).nonzero n)
    ((hb n).bound n) hg hk hM

end TaylorGalois.Mittag
