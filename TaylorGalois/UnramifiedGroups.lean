import TaylorGalois.BinomialNumberField
import TaylorGalois.AffineSplitting
import TaylorGalois.CentralField
import TaylorGalois.NewtonOrder
import TaylorGalois.PermutationGalois
import TaylorGalois.PrimeWindows

/-!
# The prime-pair argument over arbitrary number fields

At a prime unramified in the ground field, the slope denominator
divides the order of the relative group. There is no bound on the
degree of the ground field.
-/

open Polynomial NumberField IsDedekindDomain
namespace TaylorGalois

namespace Reciprocal

/-- A rational Newton edge in a relative splitting field. -/
theorem TwoEdge.relative {p j : ℕ} [Fact p.Prime] {f : ℚ[X]}
    (h : TwoEdge (pOrder p) f j)
    (F : Type*) [Field F] [NumberField F]
    (hu : ∀ P : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∉ P.asIdeal ^ 2)
    (g : F[X])
    (hs : (f.map (algebraMap ℚ g.SplittingField)).Splits) :
    j ∣ Nat.card g.Gal := by
  let K := g.SplittingField
  have : NumberField K := NumberField.of_module_finite F K
  have : Normal F K := SplittingField.instNormal g
  have : IsGalois F K := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have he : LeftEdge p f j :=
    ⟨h.constant_ne, h.constant_val, h.special_ne, h.special_val,
      fun i hi hne => .inl (h.integral i hi hne)⟩
  exact he.dvd_relative F K hu hs

end Reciprocal

namespace Central
open Binomial Reciprocal

variable (F : Type*) [Field F] [NumberField F] {n : ℕ}

private theorem map_rat_splits {f : ℚ[X]} {g : F[X]}
    (h : f.map (Rat.castHom F) = g) :
    (f.map (algebraMap ℚ g.SplittingField)).Splits := by
  have e := SplittingField.splits g
  rw [show g.map (algebraMap F g.SplittingField) =
    (f.map (Rat.castHom F)).map (algebraMap F g.SplittingField) by rw [h], map_map] at e
  rwa [show (algebraMap F g.SplittingField).comp (Rat.castHom F) =
    algebraMap ℚ g.SplittingField from Subsingleton.elim _ _] at e

theorem relative_divides {j : ℕ} (hn : 2 ≤ n) (hp : (2*j+1).Prime)
    (hl : n < 2*j+1) (hu : j ≤ n) (hF : UnramifiedAbove F n) :
    j ∣ Nat.card (central F n).Gal := by
  let K := (central F n).SplittingField
  have : Fact (2*j+1).Prime := ⟨hp⟩
  have w : Witness 1 2 n (2*j+1) j := by
    simpa [show (2*j+1)/2 = j by omega] using half_witness hn hp hl (by omega)
  have h := w.twoEdge (u := multiplier n) (fun _ hi => multiplier_ne_zero hi)
    (fun _ hi => multiplier_unit hp hl hi)
  apply h.relative F (hF _ hp hl)
  have hc : ((central ℚ n).map (algebraMap ℚ K)).Splits :=
    map_rat_splits F (g := central F n) (by simp [central, Polynomial.map_sum])
  rw [central_eq_scaled ℚ n] at hc
  have ht := T_splits (admissible_half ℚ) (by norm_num) hc
  rw [T_half] at ht
  rw [← half_eq_row]
  simpa using ht

/-- Uniform half rows in the prime-pair range with arbitrary unit weights. -/
theorem half_alternating_field (h : Pair n) (hF : UnramifiedAbove F n)
    (u : ℕ → ℚ) (hu : ∀ i ≤ n, u i ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → n < p → ∀ i ≤ n, padicValRat p (u i) = 0) :
    let f := (row 1 2 n u).map (Rat.castHom F)
    alt f ≤ image f := by
  classical
  obtain ⟨j,hj,hp,hl,hu'⟩ := h
  have : Fact (2*j+1).Prime := ⟨hp⟩
  have w : Witness 1 2 n (2*j+1) j := by
    simpa [show (2*j+1)/2 = j by omega] using
      half_witness (by omega : 2 ≤ n) hp (by omega) (by omega)
  have hi := half_irreducible_field F (show 1 ≤ n by omega) hF u hu hv
  rw [half_map] at hi
  let f := (row 1 2 n u).map (Rat.castHom F)
  let : Fact ((f.map (algebraMap F f.SplittingField)).Splits) :=
    ⟨SplittingField.splits f⟩
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective (Rat.castHom F).injective _).trans (w.degree hu)
  exact (gal_alternating_iff_large_prime_dvd (E := f.SplittingField) f hi hi.separable
    hj (by omega) (by omega)).mpr
    ((w.twoEdge hu (hv _ hp (by omega))).relative F (hF _ hp (by omega)) f
      (map_rat_splits F rfl))

theorem field_of_pair (h : Pair n) (hF : UnramifiedAbove F n) :
    FieldGroup F n := by
  classical
  obtain ⟨j,hj,hp,hl,hu⟩ := h
  apply field_of_lower F (by omega) (fun _ => hF)
  let f := central F n
  let : Fact ((f.map (algebraMap F f.SplittingField)).Splits) :=
    ⟨SplittingField.splits f⟩
  have hd : f.natDegree = n := natDegree_central F n
  exact (gal_alternating_iff_large_prime_dvd (E := f.SplittingField) f
    (central_irreducible_field F (by omega) hF) (separable_central F n) hj (by omega)
    (by omega)).mpr (relative_divides F (by omega) hp (by omega) (by omega) hF)

/-- The number field assertion of Theorem D on the full prime-pair interval. -/
theorem unramified_range (hl : 26 ≤ n) (hu : n ≤ 10000000) (hF : UnramifiedAbove F n) :
    FieldGroup F n :=
  field_of_pair F (prime_pairs n hl hu) hF

theorem unramified_small (h : (8 ≤ n ∧ n ≤ 9) ∨ (14 ≤ n ∧ n ≤ 21))
    (hF : UnramifiedAbove F n) : FieldGroup F n :=
  field_of_pair F (prime_pair_small h) hF

end Central
end TaylorGalois
