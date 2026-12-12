import TaylorGalois.NormalPlaces
import Mathlib.RingTheory.Unramified.Field

/-!
# A common unramified threshold for a number field

The generic point of the ring of integers is unramified over the integers.
A basic open subset of the unramified locus containing it excludes all primes
except those above divisors of a single nonzero rational integer.
-/

namespace TaylorGalois.Reciprocal
open NumberField Filter

theorem exists_unramified_integer (F : Type*) [Field F] [NumberField F] :
    ∃ z : ℤ, z ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p:ℤ) ∣ z →
      ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∉ P.asIdeal ^ 2 := by
  have hbot : Algebra.IsUnramifiedAt ℤ (⊥ : Ideal (𝓞 F)) := by
    let L := Localization.AtPrime (⊥ : Ideal (𝓞 F))
    have : IsLocalization (nonZeroDivisors (𝓞 F)) L := by
      rw [← Ideal.primeCompl_bot]
      infer_instance
    have : Algebra.FormallyUnramified ℚ F := .of_isSeparable _ _
    have : Algebra.FormallyUnramified ℤ ℚ := .of_isLocalization (nonZeroDivisors ℤ)
    have : Algebra.FormallyUnramified ℤ F := .comp ℤ ℚ F
    exact Algebra.FormallyUnramified.of_equiv
      ((IsLocalization.algEquiv (nonZeroDivisors (𝓞 F)) F L).restrictScalars ℤ)
  obtain ⟨r,hr,hu⟩ := Algebra.exists_formallyUnramified_of_isUnramifiedAt
    (R := ℤ) (⊥ : Ideal (𝓞 F))
  have hr' : Ideal.span {r} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr
    (fun h => hr (Ideal.mem_bot.mpr h))
  obtain ⟨z,hz,hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Ideal.under_ne_bot ℤ hr')
  refine ⟨z,hz0,fun p hp hnp P hP => ?_⟩
  have hm : (p : 𝓞 F) ∈ P.asIdeal := Ideal.pow_le_self (by decide : 2 ≠ 0) hP
  have hn : r ∉ P.asIdeal := by
    intro h
    have hle : Ideal.span {r} ≤ P.asIdeal := by rw [Ideal.span_singleton_le_iff_mem]; exact h
    have hz' : z ∈ P.asIdeal.under ℤ := hle hz
    rw [Places.over_span hp P.asIdeal hm, Ideal.mem_span_singleton] at hz'
    exact hnp hz'
  have : Algebra.IsUnramifiedAt ℤ P.asIdeal :=
    Algebra.basicOpen_subset_unramifiedLocus_iff.mpr hu
      (show (⟨P.asIdeal,inferInstance⟩ : PrimeSpectrum (𝓞 F)) ∈ PrimeSpectrum.basicOpen r from hn)
  exact (Places.ramifies_iff hp P.asIdeal hm).mpr hP (Ideal.ramificationIdx_eq_one _ _)

/-- Every sufficiently large rational prime is unramified in a fixed number field. -/
theorem eventually_unramifiedAbove (F : Type*) [Field F] [NumberField F] :
    ∀ᶠ n in atTop, UnramifiedAbove F n := by
  obtain ⟨z,hz,h⟩ := exists_unramified_integer F
  filter_upwards [eventually_ge_atTop z.natAbs] with n hn
  intro p hp hpn
  apply h p hp
  rw [Int.natCast_dvd]
  exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hz) (lt_of_le_of_lt hn hpn)

end TaylorGalois.Reciprocal
