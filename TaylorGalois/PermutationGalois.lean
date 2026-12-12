import TaylorGalois.PermutationJordan
import Mathlib.FieldTheory.PolynomialGaloisGroup

/-!
# The large-prime criterion on actual roots

We use the image of the canonical faithful Galois representation over
any extension in which the polynomial splits.
-/

open Polynomial MulAction Equiv.Perm

namespace TaylorGalois

variable {F E : Type*} [Field F] [Field E] [Algebra F E] (f : F[X])
    [Fact ((f.map (algebraMap F E)).Splits)]

theorem gal_range_pretransitive (hirr : Irreducible f) :
    IsPretransitive (Gal.galActionHom f E).range (f.rootSet E) := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨u,hu⟩ := (Gal.galAction_isPretransitive f E hirr).exists_smul_eq x y
  exact ⟨⟨Gal.galActionHom f E u, u, rfl⟩, hu⟩

variable [DecidableEq (f.rootSet E)]

/-- For any prescribed prime in the interval, divisibility of the Galois
group order characterizes containment of the alternating group. -/
theorem gal_alternating_iff_large_prime_dvd (hirr : Irreducible f) (hs : f.Separable)
    {p : ℕ} (hp : Nat.Prime p) (hl : f.natDegree < 2 * p) (hu : p + 3 ≤ f.natDegree) :
    alternatingGroup (f.rootSet E) ≤ (Gal.galActionHom f E).range ↔
      p ∣ Nat.card f.Gal := by
  have he : Nat.card (f.rootSet E) = f.natDegree := by
    rw [Nat.card_eq_fintype_card]
    exact card_rootSet_eq_natDegree hs Fact.out
  have hcard := Nat.card_congr (MonoidHom.ofInjective (Gal.galActionHom_injective f E)).toEquiv
  rw [← he] at hl hu
  rw [hcard]
  constructor
  · intro ha
    obtain ⟨_,σ,hσ,hpart⟩ := (alternating_iff_transitive_prime_part hp hl hu).mp ha
    have hd := orderOf_dvd_natCard (⟨σ,hσ⟩ : (Gal.galActionHom f E).range)
    rw [Subgroup.orderOf_mk] at hd
    exact (dvd_of_mem_cycleType hpart).trans hd
  · intro hd
    have := gal_range_pretransitive (E := E) f hirr
    exact alternating_of_large_prime_dvd hp hl hu hd

theorem gal_alternating_iff_large_prime_dvd_finrank (hirr : Irreducible f) (hs : f.Separable)
    {p : ℕ} (hp : Nat.Prime p) (hl : f.natDegree < 2 * p) (hu : p + 3 ≤ f.natDegree) :
    alternatingGroup (f.rootSet E) ≤ (Gal.galActionHom f E).range ↔
      p ∣ Module.finrank F f.SplittingField := by
  rw [← Gal.card_of_separable hs]
  exact gal_alternating_iff_large_prime_dvd f hirr hs hp hl hu

end TaylorGalois
