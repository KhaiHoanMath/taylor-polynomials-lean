import TaylorGalois.NormalPlaces
import TaylorGalois.TailOrbit
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Discriminant support of a field fixed by inertia

The orbit field in the trinomial argument is fixed by every inertia
group used to generate the normal subgroup. We prove directly that
these rational primes do not divide its field discriminant. The proof
compares the absolute and relative inertia groups and then uses the
ramification-index formula in a tower.
-/

noncomputable section
namespace TaylorGalois.Tail

open NumberField IntermediateField

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]

/-- If absolute inertia fixes a subfield, the prime below it is
unramified in that subfield. -/
theorem ramificationIdx_eq_one_of_inertia_fixes (E : IntermediateField ℚ L)
    {p : ℕ} (hp : p.Prime) (J : Ideal (𝓞 L)) [J.IsPrime]
    (hJ : (p : 𝓞 L) ∈ J)
    (hf : ∀ σ ∈ J.inertia Gal(L/ℚ), ∀ x : E, σ (x : L) = x) :
    (J.under (𝓞 E)).ramificationIdx ℤ = 1 := by
  have : IsGalois E L := IsGalois.tower_top_of_isGalois ℚ E L
  let Q := J.under (𝓞 E)
  have hpQ : (p : 𝓞 E) ∈ Q := by
    rw [show Q = J.under (𝓞 E) from rfl, Ideal.mem_under, map_natCast]
    exact hJ
  have hQ : Q ≠ ⊥ := fun he =>
    (Nat.cast_ne_zero.mpr hp.ne_zero) (Ideal.mem_bot.mp (he ▸ hpQ))
  have h0 : J.under ℤ ≠ ⊥ := by
    rw [Places.over_span hp J hJ]
    exact Submodule.span_singleton_eq_bot.mp.mt (by exact_mod_cast hp.ne_zero)
  let res : Gal(L/E) →* Gal(L/ℚ) := AlgEquiv.restrictScalarsHom ℚ
  have he : (J.inertia Gal(L/E)).map res = J.inertia Gal(L/ℚ) := by
    apply le_antisymm
    · rintro _ ⟨τ,hτ,rfl⟩
      exact hτ
    · intro σ hσ
      let τ : Gal(L/E) := { σ.toRingEquiv with commutes' := hf σ hσ }
      exact ⟨τ,hσ,rfl⟩
  have hcard := congrArg (fun H : Subgroup Gal(L/ℚ) => Nat.card H) he
  rw [Subgroup.card_map_of_injective (show Function.Injective res from
      AlgEquiv.restrictScalars_injective ℚ),
    Places.relative_card J hQ, Places.absolute_card J h0] at hcard
  have ht := Ideal.ramificationIdx_tower (R := ℤ) Q J
  have hn := J.ramificationIdx_pos (𝓞 E)
  change Q.ramificationIdx ℤ = 1
  nlinarith

/-- Killing all inertia groups above a rational prime removes that
prime from the discriminant of the fixed subfield. -/
theorem not_dvd_discr_of_inertia_fixes (E : IntermediateField ℚ L)
    {p : ℕ} (hp : p.Prime)
    (hf : ∀ (J : Ideal (𝓞 L)), J.IsPrime → (p : 𝓞 L) ∈ J →
      ∀ σ ∈ J.inertia Gal(L/ℚ), ∀ x : E, σ (x : L) = x) :
    ¬ (p : ℤ) ∣ NumberField.discr E := by
  apply (NumberField.not_dvd_discr_iff_forall_mem E (𝓞 E)
    (Nat.prime_iff_prime_int.mp hp)).mpr
  intro Q hQ hpQ
  obtain ⟨⟨J,hJ,hJQ⟩⟩ := (inferInstance : Nonempty (Q.primesOver (𝓞 L)))
  have hpJ : (p : 𝓞 L) ∈ J := by
    rw [J.over_def Q, Ideal.mem_under] at hpQ
    simpa only [Int.cast_natCast, map_natCast] using hpQ
  have he := ramificationIdx_eq_one_of_inertia_fixes E hp J hpJ (hf J hJ hpJ)
  rw [← J.over_def Q] at he
  exact Ideal.ramificationIdx_eq_one_iff.mp he

/-- Every inertia group contained in a normal subgroup fixes its orbit
field. Thus all primes outside the chosen exceptional set are absent
from the orbit-field discriminant. -/
theorem orbitField_not_dvd_discr (H : Subgroup Gal(L/ℚ)) [H.Normal] (β : L)
    {p : ℕ} (hp : p.Prime)
    (hH : ∀ (J : Ideal (𝓞 L)), J.IsPrime → (p : 𝓞 L) ∈ J →
      J.inertia Gal(L/ℚ) ≤ H) :
    ¬ (p : ℤ) ∣ NumberField.discr (orbitField H β) := by
  apply not_dvd_discr_of_inertia_fixes _ hp
  intro J hJ hpJ σ hσ x
  exact (mem_fixedField_iff H (x : L)).mp
    (orbitField_le_fixed H β x.property) σ (hH J hJ hpJ hσ)

/-- A nonzero field discriminant supported at one prime is an
absolute power of that prime. -/
theorem discr_prime_power (E : Type*) [Field E] [NumberField E] (q : ℕ)
    (hu : ∀ p : ℕ, p.Prime → p ≠ q → ¬ (p : ℤ) ∣ NumberField.discr E) :
    ∃ e : ℕ, (NumberField.discr E).natAbs = q^e := by
  refine ⟨(NumberField.discr E).natAbs.factorization q,
    Nat.eq_pow_of_factorization_eq_single (Int.natAbs_ne_zero.mpr (discr_ne_zero E)) ?_⟩
  ext p
  by_cases he : p = q
  · subst p
    simp
  rw [Finsupp.single_eq_of_ne he]
  by_cases hp : p.Prime
  · apply Nat.factorization_eq_zero_of_not_dvd
    simpa only [← Int.natCast_dvd] using hu p hp he
  · exact Nat.factorization_eq_zero_of_not_prime _ hp

/-- An integral nonzero discriminant having no odd prime divisor is
an absolute power of two. -/
theorem discr_two_power (E : Type*) [Field E] [NumberField E]
    (hu : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p : ℤ) ∣ NumberField.discr E) :
    ∃ e : ℕ, (NumberField.discr E).natAbs = 2^e :=
  discr_prime_power E 2 hu

/-- Inertia outside one exceptional prime removes every other prime
from the discriminant of the orbit field. -/
theorem orbitField_discr_prime_power (H : Subgroup Gal(L/ℚ)) [H.Normal] (β : L)
    (q : ℕ)
    (hH : ∀ (p : ℕ), p.Prime → p ≠ q → ∀ (J : Ideal (𝓞 L)),
      J.IsPrime → (p : 𝓞 L) ∈ J → J.inertia Gal(L/ℚ) ≤ H) :
    ∃ e : ℕ, (NumberField.discr (orbitField H β)).natAbs = q^e := by
  apply discr_prime_power
  exact fun p hp he => orbitField_not_dvd_discr H β hp (hH p hp he)

theorem orbitField_discr_two_power (H : Subgroup Gal(L/ℚ)) [H.Normal] (β : L)
    (hH : ∀ (p : ℕ), p.Prime → p ≠ 2 → ∀ (J : Ideal (𝓞 L)),
      J.IsPrime → (p : 𝓞 L) ∈ J → J.inertia Gal(L/ℚ) ≤ H) :
    ∃ e : ℕ, (NumberField.discr (orbitField H β)).natAbs = 2^e := by
  apply discr_two_power
  exact fun p hp he => orbitField_not_dvd_discr H β hp (hH p hp he)

end TaylorGalois.Tail
