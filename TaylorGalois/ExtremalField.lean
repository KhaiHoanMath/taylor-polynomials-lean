import TaylorGalois.ExtremalProgression
import TaylorGalois.ExtremalAttainment

/-!
# The comparison field in Corollary 4.10

The argument only needs the original quadratic twists to stay square,
and at most one further specified negative integer to become a square.
In particular, no field enlargement is needed when the ground field
has no quadratic subfield, as happens for all odd degrees.
-/

namespace TaylorGalois.Extremal
open Polynomial Sieve Binomial Binomial.CountField

variable (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
  {a : ℤ} {b : ℕ}

/-- Characterizes what is required of the field on the binomial side.
The second condition is vacuous for a field with trivial twist group. -/
def ComparisonField (a : ℤ) (b : ℕ) : Prop :=
  (∀ δ ∈ twists F, IsSquare (δ:E)) ∧
  (∀ δ ∈ twists F, δ ≠ 1 →
    ∀ d : ℤ, second b d → 2 * (representative a b % modulus a b) < modulus a b →
    IsSquare (d:E))

omit [NumberField E] in
/-- Any extension containing the indicated square root will work. -/
theorem comparison_of_extension [Algebra F E]
    (hs : ∀ d : ℤ, second b d → 2 * (representative a b % modulus a b) < modulus a b →
      IsSquare (d:E)) : ComparisonField F E a b := by
  refine ⟨fun δ hδ => ?_,fun _ _ _ => hs⟩
  obtain ⟨x,hx⟩ := (mem_twists.mp hδ).2
  exact ⟨algebraMap F E x, by rw [← map_mul, ← hx,map_intCast]⟩

theorem comparison_of_ordinary (a : ℤ)
    (hb : b ∉ ({2,3,4,6,10,12} : Finset ℕ)) : ComparisonField F F a b := by
  apply comparison_of_extension
  intro d h _
  simp only [Finset.mem_insert,Finset.mem_singleton] at hb
  unfold second at h
  omega

theorem comparison_of_trivial_twists (a : ℤ) (b : ℕ)
    (h : ∀ δ ∈ twists F, δ = 1) : ComparisonField F F a b :=
  ⟨fun _ hδ => (mem_twists.mp hδ).2, fun _ hδ hn => (hn (h _ hδ)).elim⟩

open IntermediateField

/-- An elementary detection of a nontrivial quadratic subfield from
a nontrivial signed squarefree twist. -/
theorem quadratic_of_twist {δ : ℤ} (hd : δ ∈ twists F) (hn : δ ≠ 1) :
    ∃ L : IntermediateField ℚ F, Module.finrank ℚ L = 2 := by
  obtain ⟨hs,hδ⟩ := mem_twists.mp hd
  obtain ⟨x,hx⟩ := hδ
  have hq : ¬IsSquare (δ:ℚ) := by
    rw [Rat.isSquare_intCast_iff]
    rintro ⟨y,hy⟩
    have hu : IsUnit y := hs y ⟨1,by rw [mul_one];exact hy⟩
    apply hn
    rcases Int.isUnit_iff.mp hu with h|h <;> simp [hy,h]
  have hi := IsIntegral.of_finite ℚ x
  have hx' : x^2 = algebraMap ℚ F (δ:ℚ) := by
    rw [sq,← hx,map_intCast]
  have hm : x ∉ (algebraMap ℚ F).range := by
    rintro ⟨y, hy⟩
    exact hq ⟨y, (algebraMap ℚ F).injective (by rw [map_mul,hy,← sq,hx'])⟩
  have he : X^2 - Polynomial.C (δ:ℚ) = minpoly ℚ x := by
    apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi)
      (monic_X_pow_sub_C _ (by decide))
    · exact minpoly.dvd ℚ x (by simp [hx'])
    · rw [natDegree_X_pow_sub_C]
      exact (minpoly.two_le_natDegree_iff hi).mpr hm
  exact ⟨ℚ⟮x⟯,by rw [IntermediateField.adjoin.finrank hi,← he,natDegree_X_pow_sub_C]⟩

theorem comparison_of_no_quadratic (a : ℤ) (b : ℕ)
    (h : ¬∃ L : IntermediateField ℚ F, Module.finrank ℚ L = 2) :
    ComparisonField F F a b :=
  comparison_of_trivial_twists F a b (fun _ hd => by_contra fun hn =>
    h (quadratic_of_twist F hd hn))

theorem comparison_of_odd (a : ℤ) (b : ℕ) (h : Odd (Module.finrank ℚ F)) :
    ComparisonField F F a b := by
  apply comparison_of_no_quadratic
  rintro ⟨L,hL⟩
  have hd : 2 ∣ Module.finrank ℚ F :=
    ⟨Module.finrank L F, by rw [← hL,Module.finrank_mul_finrank]⟩
  exact Nat.not_even_iff_odd.mpr h (even_iff_two_dvd.mpr hd)


/-- A complete test forces exceptionality on the binomial side. -/
theorem ComparisonField.criterion {K L : Type*} [Field K] [NumberField K] [Field L] [CharZero L]
    (he : ComparisonField K L a b) {δ d:ℤ} {n t:ℕ}
    (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) (hn : Even n)
    (hδ : δ ∈ twists K) (hd : Squarefree d)
    (ht : δ * numerator a b n = d*(t:ℤ)^2)
    (test : CompleteTest (modulus a b) (representative a b) d) :
    Binomial.CountField.criterion L a b n := by
  have hs : IsSquare (d:L) := by
    rcases test.alternatives (modulus_ge ha hb) (modulus_cases ha) hd
        (representative_coprime ha hb) with h|⟨h,hlo⟩
    · rw [h]; simp
    · apply he.2 δ hδ _ d h hlo
      intro heq
      rw [heq,one_mul] at ht
      exact no_second ha hn h ht
  have hi : (δ:L) * (numerator a b n:L) = (d:L)*(t:L)^2 := by exact_mod_cast ht
  obtain ⟨z,hz⟩ := he.1 δ hδ
  have hdn : (δ:L) ≠ 0 := Int.cast_ne_zero.mpr (mem_twists.mp hδ).1.ne_zero
  have hz0 : z ≠ 0 := fun h => hdn (by rw [hz,h,zero_mul])
  have hsq : IsSquare (numerator a b n:L) := by
    apply (Binomial.CountField.isSquare_mul_sq hz0).mp
    rw [sq,← hz,mul_comm,hi]
    exact hs.mul (IsSquare.sq _)
  exact ⟨hn,by simpa only [numerator,Int.cast_mul,Int.cast_add,Int.cast_natCast,
    Int.cast_pow,Int.cast_neg,Int.cast_one] using hsq⟩

end TaylorGalois.Extremal
