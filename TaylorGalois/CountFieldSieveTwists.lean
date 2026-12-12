import TaylorGalois.CountFieldTest

/-!
# Rational twists that become squares in a number field

A rational number that is a square in the field has a signed squarefree
representative from the finite set `twists F`. Multiplying by that
representative makes the rational number itself a square over ℚ.
-/

namespace TaylorGalois.Sieve

open Finset Binomial.CountField

/-- Signed squarefree decomposition, with a strictly positive root. -/
theorem signed_factor {x : ℤ} (hx : x ≠ 0) :
    ∃ d : ℤ, ∃ t : ℕ, Squarefree d ∧ 0 < t ∧ x = d*(t:ℤ)^2 := by
  obtain ⟨d,t,hd,ht,he⟩ := factor_exists (Int.natAbs_pos.mpr hx)
  have he' : (x.natAbs : ℤ) = (d:ℤ)*(t:ℤ)^2 := by exact_mod_cast he
  rcases Int.natAbs_eq x with h|h
  · exact ⟨d,t,by simpa [← Int.squarefree_natAbs] using hd,ht,h.trans he'⟩
  · refine ⟨-(d:ℤ),t,?_,ht,?_⟩
    · rwa [← Int.squarefree_natAbs, Int.natAbs_neg, Int.natAbs_natCast]
    · rw [neg_mul, ← he']
      exact h

variable {F : Type*} [Field F] [NumberField F] {δ : ℤ}

noncomputable def twists (F : Type*) [Field F] [NumberField F] : Finset ℤ :=
  (classes F 1).image (fun k => (-1:ℤ)^k.1 * k.2)

theorem twists_card (F : Type*) [Field F] [NumberField F] :
    (twists F).card ≤ Module.finrank ℚ F :=
  card_image_le.trans (card_classes F 1)

theorem mem_twists : δ ∈ twists F ↔ Squarefree δ ∧ IsSquare (δ:F) := by
  constructor
  · intro h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    obtain ⟨_,_,hs,hq⟩ := mem_classes.mp hk
    constructor
    · simpa [← Int.squarefree_natAbs, Int.natAbs_mul, Int.natAbs_pow] using hs
    · simpa using hq
  · rintro ⟨hs,hq⟩
    have hd := Int.squarefree_natAbs.mpr hs
    obtain ⟨i,hi,he⟩ : ∃ i : ℕ, i ≤ 1 ∧ (-1:ℤ)^i * δ.natAbs = δ := by
      rcases Int.natAbs_eq δ with h|h
      · exact ⟨0,by decide,by simpa using h.symm⟩
      · exact ⟨1,by decide,by simpa using h.symm⟩
    refine mem_image.mpr ⟨(i,δ.natAbs),mem_classes.mpr ⟨one_ne_zero,hi,hd,?_⟩,he⟩
    rw [← he] at hq
    simpa using hq

/-- The finite twist set works for every rational number, including zero. -/
theorem exists_twist {x : ℚ} (hx : IsSquare (x:F)) :
    ∃ δ ∈ twists F, IsSquare ((δ:ℚ)*x) := by
  by_cases h : x = 0
  · exact ⟨1,mem_twists.mpr ⟨squarefree_one,by simp⟩,by simp [h]⟩
  have hden : (x.den:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
  obtain ⟨δ,t,hδ,ht,he⟩ := signed_factor
    (mul_ne_zero (Rat.num_ne_zero.mpr h) (Nat.cast_ne_zero.mpr x.den_ne_zero : (x.den:ℤ) ≠ 0))
  have hrat : x * (x.den:ℚ)^2 = (δ:ℚ)*(t:ℚ)^2 := by
    rw [sq, ← mul_assoc, ← (div_eq_iff hden).mp (Rat.num_div_den x)]
    exact_mod_cast he
  have hF : (x:F)*(x.den:F)^2 = (δ:F)*(t:F)^2 := by
    exact_mod_cast congrArg (Rat.cast : ℚ → F) hrat
  refine ⟨δ,mem_twists.mpr ⟨hδ,?_⟩,?_⟩
  · apply (isSquare_mul_sq (Nat.cast_ne_zero.mpr ht.ne' : (t:F) ≠ 0)).mp
    rw [← hF]
    exact hx.mul (IsSquare.sq _)
  · apply (isSquare_mul_sq hden).mp
    rw [mul_assoc, hrat, ← mul_assoc, ← sq]
    exact (IsSquare.sq _).mul (IsSquare.sq _)

end TaylorGalois.Sieve
