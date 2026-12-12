import TaylorGalois.CatFrobDiscr
import TaylorGalois.CatFrobInertia
import TaylorGalois.CatFrobSmall
import TaylorGalois.CatFrobTransfer
import TaylorGalois.BaseChange
import TaylorGalois.Seki

/-!
# Catalan sections over number fields

The rational symmetric group survives base change beyond the ramification
bound. To verify the sign on the normal closure, we use an even-length
inertia cycle, except in degrees 2, 3, 4 and 6 where the discriminant
has order one at an explicit large prime.
-/

open Polynomial Equiv Equiv.Perm IntermediateField
open scoped Classical

namespace TaylorGalois.Catalan
open Central Reciprocal

variable (F : Type*) [Field F] [NumberField F] {n p : ℕ}

/-- One large prime of order one in the rational discriminant implies
a nonsquare in every field unramified there. -/
private theorem nonsquare_at_prime (hu : UnramifiedAbove F n)
    (hn : 0 < n) (hp : p.Prime) (hl : n < p) {d : ℕ}
    (hd : (Q ℚ n).discr = (d : ℚ) ∨ (Q ℚ n).discr = -(d : ℚ))
    (h₁ : p ∣ d) (h₂ : ¬ p^2 ∣ d) : ¬ IsSquare (Q F n).discr := by
  have : Fact p.Prime := ⟨hp⟩
  have h₀ : d ≠ 0 := by rintro rfl; exact h₂ (dvd_zero _)
  have hv : padicValRat p (d : ℚ) = 1 := by
    have ha := hp.factorization_pos_of_dvd h₀ h₁
    have hb := (hp.pow_dvd_iff_le_factorization h₀ (k := 2)).not.mp h₂
    rw [padicValRat.of_nat, ← Nat.factorization_def _ hp]
    omega
  have hD : padicValRat p (Q ℚ n).discr = 1 := by
    rcases hd with h | h
    · rwa [h]
    · rwa [h,padicValRat.neg]
  have hne : (Q ℚ n).discr ≠ 0 := by
    intro h
    rw [h, padicValRat.zero] at hD
    contradiction
  obtain ⟨v,hv'⟩ := exists_order F hp (hu p hp hl)
  rw [← map_Q (algebraMap ℚ F), discr_map_field _ _ (by rwa [(Q_monic n).2])]
  rintro ⟨z,hz⟩
  change ((Q ℚ n).discr : F) = z * z at hz
  have hz0 : z ≠ 0 := by
    intro he
    rw [he,mul_zero] at hz
    exact (Rat.cast_ne_zero.mpr hne) hz
  apply_fun v.val at hz
  rw [hv' _ hne, hD, v.mul hz0 hz0] at hz
  omega

/-- A prime giving an even-length inertia cycle. -/
def EvenPrime (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ n+1 < p ∧ p ≤ 2*n ∧ 2 ∣ n-(p-1)/2 ∧ 2 ≤ n-(p-1)/2

private theorem small_even_prime (hl : 7 ≤ n) (hu : n ≤ 32) : EvenPrime n := by
  unfold EvenPrime
  interval_cases n
  · exact ⟨11,by decide⟩
  · exact ⟨13,by decide⟩
  · exact ⟨11,by decide⟩
  · exact ⟨13,by decide⟩
  · exact ⟨19,by decide⟩
  · exact ⟨17,by decide⟩
  · exact ⟨19,by decide⟩
  · exact ⟨17,by decide⟩
  · exact ⟨19,by decide⟩
  · exact ⟨29,by decide⟩
  · exact ⟨19,by decide⟩
  · exact ⟨29,by decide⟩
  · exact ⟨23,by decide⟩
  · exact ⟨29,by decide⟩
  · exact ⟨23,by decide⟩
  · exact ⟨29,by decide⟩
  · exact ⟨31,by decide⟩
  · exact ⟨29,by decide⟩
  · exact ⟨31,by decide⟩
  · exact ⟨29,by decide⟩
  · exact ⟨31,by decide⟩
  · exact ⟨37,by decide⟩
  · exact ⟨31,by decide⟩
  · exact ⟨37,by decide⟩
  · exact ⟨43,by decide⟩
  · exact ⟨37,by decide⟩

private theorem nonsquare_of_even_prime (hu : UnramifiedAbove F n)
    (hs : (Q ℚ n).Separable) (h : EvenPrime n) : ¬ IsSquare (Q F n).discr := by
  obtain ⟨p,hp,hl,hp',he,hd⟩ := h
  have hsep : (Q F n).Separable := by
    rw [← map_Q (algebraMap ℚ F)]
    exact hs.map
  obtain ⟨δ,hδ,hc,hlen⟩ := image_cycle F hp hl hp' hd hsep (hu p hp (by omega))
  intro hsq
  have hpos : 0 < (Q F n).natDegree := by rw [(Q_monic n).2]; omega
  have hsign := mem_alternatingGroup.mp ((image_le_alt_iff _ hsep hpos).mpr hsq hδ)
  rw [hc.sign, hlen, (even_iff_two_dvd.mpr he).neg_one_pow] at hsign
  norm_num at hsign

/-- The sign obstruction persists over every field unramified above n. -/
theorem nonsquare_Q_field (hn : 2 ≤ n) (hu : UnramifiedAbove F n)
    (hs : (Q ℚ n).Separable) (hp : 33 ≤ n → EvenPrime n) :
    ¬ IsSquare (Q F n).discr := by
  by_cases h : 7 ≤ n
  · apply nonsquare_of_even_prime F hu hs
    rcases le_or_gt 33 n with hl | hl
    · exact hp hl
    · exact small_even_prime h (by omega)
  have h6 : n ≤ 6 := by omega
  interval_cases n
  · exact nonsquare_at_prime F hu (by decide) (p := 7) (d := 7) (by decide)
      (by decide) (.inr (by norm_num [discr_Q_two])) (by decide) (by decide)
  · exact nonsquare_at_prime F hu (by decide) (p := 181) (d := 543) (by norm_num)
      (by decide) (.inr (by norm_num [discr_Q_three])) (by decide) (by decide)
  · exact nonsquare_at_prime F hu (by decide) (p := 4409) (d := 533489) (by norm_num)
      (by decide) (.inl (by norm_num [discr_Q_four])) (by decide) (by decide)
  · exact nonsquare_of_even_prime F hu hs ⟨7,by decide⟩
  · exact nonsquare_at_prime F hu (by decide) (p := 181) (d := 1318026434480736) (by norm_num)
      (by decide) (.inr (by norm_num [discr_Q_six])) (by decide) (by decide)

/-- Transfer of the Catalan symmetric group, without a bound on the field degree. -/
theorem symmetric_Q_field (hl : 1 ≤ n) (hF : UnramifiedAbove F n)
    (hs : (Q ℚ n).Separable) (ht : image (Q ℚ n) = ⊤) (hp : 33 ≤ n → EvenPrime n) :
    image (Q F n) = ⊤ := by
  by_cases h1 : n = 1
  · subst n
    have hi : Irreducible (Q F 1) := by
      apply irreducible_of_degree_eq_one
      rw [degree_eq_natDegree (Q_monic 1).1.ne_zero, (Q_monic 1).2, Nat.cast_one]
    apply image_eq_top_small hi hi.separable (by rw [(Q_monic 1).2]; decide)
    rw [(Q_monic 1).2]; omega
  let E := AlgebraicClosure F
  have : IsAlgClosure ℚ E := ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ F E⟩
  have : Nonempty (F →ₐ[ℚ] E) := ⟨IsScalarTower.toAlgHom ℚ F E⟩
  let M := ↥(IntermediateField.normalClosure ℚ F E)
  have : IsNormalClosure ℚ F M := isNormalClosure_normalClosure ℚ F E
  have : Normal ℚ M := IsNormalClosure.normal (K := F)
  have : NumberField M := NumberField.of_module_finite ℚ M
  have hu : UnramifiedAbove M n := Places.unramified_above hF
  rw [← map_Q (algebraMap ℚ F)]
  apply Transfer.symmetric_of_normal_extension _ F M hs (by rwa [(Q_monic n).2]) ht
  rw [map_Q]
  exact nonsquare_Q_field M (by omega) hu hs hp

theorem symmetric_Q_field_le_32 (hl : 1 ≤ n) (hu : n ≤ 32) (hF : UnramifiedAbove F n) :
    image (Q F n) = ⊤ :=
  symmetric_Q_field F hl hF (irreducible_Q hl).separable (symmetric_Q_le_32 hl hu) (by omega)

end TaylorGalois.Catalan
