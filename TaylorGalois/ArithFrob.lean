import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.Data.ZMod.QuotientRing

/-!
# Arithmetic Frobenius in number fields

A rational prime admits a reduction of the ring of integers and a Galois
automorphism inducing the p-th power map on the residue field. The
existence statement does not require unramifiedness.
-/

open NumberField

namespace TaylorGalois

/-- A choice of arithmetic Frobenius at a prime over `p`. -/
theorem exists_arithFrob (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    {p : ℕ} (hp : p.Prime) :
    ∃ (k : Type) (_ : Field k) (_ : Finite k) (_ : CharP k p) (ρ : 𝓞 K →+* k) (σ : K ≃ₐ[ℚ] K),
      ∀ x : 𝓞 K, ρ (σ • x) = (ρ x) ^ p := by
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpn : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have : I.IsPrime := (Ideal.span_singleton_prime hpn).mpr (Nat.prime_iff_prime_int.mp hp)
  obtain ⟨J, hJ, hc⟩ := I.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := 𝓞 K) (by
      intro z hz
      change (z : 𝓞 K) = 0 at hz
      rw [Int.cast_eq_zero.mp hz]
      exact I.zero_mem)
  have hm : ∀ m : ℕ, (m : 𝓞 K) ∈ J ↔ p ∣ m := by
    intro m
    rw [← Int.natCast_dvd_natCast, ← Ideal.mem_span_singleton]
    change (m : 𝓞 K) ∈ J ↔ (m : ℤ) ∈ I
    rw [← hc, Ideal.mem_comap, map_natCast]
  have hn : J ≠ ⊥ := by
    intro h
    have ht := (hm p).mpr (dvd_refl p)
    rw [h, Ideal.mem_bot] at ht
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) ht
  have hmax : J.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hn hJ
  let _ := Ideal.Quotient.field J
  have : Finite (𝓞 K ⧸ J) := J.finiteQuotientOfFreeOfNeBot hn
  have hchar : CharP (𝓞 K ⧸ J) p := (charP_iff _ _).mpr (by
    intro m
    rw [← map_natCast (Ideal.Quotient.mk J), Ideal.Quotient.eq_zero_iff_mem]
    exact hm m)
  have hcard : Nat.card (ℤ ⧸ J.under ℤ) = p := by
    rw [Ideal.under_def, hc]
    exact (Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv).trans (Nat.card_zmod p)
  have : Algebra.IsInvariant ℤ (𝓞 K) Gal(K/ℚ) := by
    refine ⟨fun x hx ↦ (Algebra.isInvariant_of_isGalois ℤ ℚ K (𝓞 K)).1 x (fun σ ↦ ?_)⟩
    apply RingOfIntegers.ext
    exact (algebraMap_galRestrict_apply ℤ σ x).trans (congrArg RingOfIntegers.val (hx σ))
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) J
  refine ⟨𝓞 K ⧸ J, inferInstance, inferInstance, hchar, Ideal.Quotient.mk J, σ, ?_⟩
  intro x
  rw [← hcard]
  exact hσ.mk_apply x

end TaylorGalois
