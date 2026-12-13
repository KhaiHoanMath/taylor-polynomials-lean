import TaylorGalois.HalfFiniteGroup
import TaylorGalois.CountFieldGalois

/-!
# Binomial classification at the finite reduced half-integral cutoff

The same prime certificates apply to binomial sections by the affine
change of variables already formalized in the project. Their odd-degree
inertia element also removes the large-degree hypothesis from the
discriminant classification on this finite range.
-/

namespace TaylorGalois.Binomial
open PrimeSupply Reciprocal Polynomial Central
open scoped Classical

variable (F : Type*) [Field F] [NumberField F] {a : ℤ} {n : ℕ}

/-- Alternating containment and odd-degree symmetry throughout the
initial finite range for all allowed half-integral binomial sections. -/
theorem half_group_finite (ha : a.natAbs.Coprime 2)
    (hn : 100 ≤ n) (hn' : n < 3000) (habs : 100 * a.natAbs ≤ n)
    (hF : UnramifiedAbove F n) :
    let g := B ((a : F) / 2) n
    Irreducible g ∧ alt g ≤ image g ∧ (Odd n → image g = ⊤) := by
  obtain ⟨p, q, hp, hq, hpq, hl, hh⟩ := Primes.HalfFinite.two_primes n hn hn'
  obtain ⟨j, wp, hj, he⟩ := half_witness_in_window ha hn habs hp hl (by omega)
  have hlq : 3 * n < 2 * q := by omega
  obtain ⟨k, wq, hk, heq⟩ := half_witness_in_window ha hn habs hq hlq hh
  have hnd := nonintegral ha (by decide : 2 ≤ 2)
  have hi := irreducible_B_field_of_witnesses F (by decide : 2 ≠ 0) hnd wp wq
    (by omega) (by omega) hF
  obtain ⟨p', j', hp', hl', hj', hk', hcop, he'⟩ :=
    Primes.HalfFinite.coprime_index hnd hn hn' habs
  have w := half_witness_of_equation hn hp' hl' hj' (by omega) he'
  exact ⟨hi, Inertia.large_of_cycles hi (natDegree_B (admissible_rat F (by decide) hnd) n)
    hj' hk' hcop (Inertia.binomial_cycles (by decide) hnd w (hF p' hp' w.large))⟩

/-- Both directions of Theorem C at the reduced half-integral cutoff
on the initial finite range. -/
theorem half_classification_finite (ha : a.natAbs.Coprime 2)
    (hn : 100 ≤ n) (hn' : n < 3000) (habs : 100 * a.natAbs ≤ n)
    (hF : UnramifiedAbove F n) :
    let g := B ((a : F) / 2) n
    Irreducible g ∧ (image g = alt g ↔ CountField.criterion F a 2 n) ∧
      (image g = ⊤ ↔ ¬CountField.criterion F a 2 n) := by
  obtain ⟨hi, hg, ho⟩ := half_group_finite F ha hn hn' habs hF
  let g := B ((a : F) / 2) n
  have hnd := nonintegral ha (by decide : 2 ≤ 2)
  have hsep : g.Separable := separable_B (admissible_rat F (by decide) hnd) n
  have hdeg : 2 ≤ g.natDegree := by
    have hd : g.natDegree = n := by
      simpa [g] using natDegree_B (admissible_rat F (by decide) hnd) n
    omega
  have hne := CountField.alt_ne_top g hsep hdeg
  have hsquare : IsSquare g.discr ↔ CountField.criterion F a 2 n := by
    rcases Nat.even_or_odd n with he | he
    · simpa [g, CountField.criterion, he] using
        isSquare_discr_rat_iff F (by decide : 2 ≠ 0) hnd (by omega) he
    · apply iff_of_false ?_ (fun h ↦ (Nat.not_even_iff_odd.mpr he) h.1)
      intro hsq
      have hle := (image_le_alt_iff g hsep (by omega)).mpr hsq
      rw [show image g = ⊤ from ho he] at hle
      exact hne (top_le_iff.mp hle)
  let : Fact ((g.map (algebraMap F g.SplittingField)).Splits) := ⟨SplittingField.splits g⟩
  have hclass := Sign.galois_image_of_alternating_containment
    (E := g.SplittingField) g hsep (by omega) hg
  rw [← hsquare]
  refine ⟨hi, ⟨fun he ↦ (image_le_alt_iff g hsep (by omega)).mp he.le, hclass.1⟩,
    ⟨?_, hclass.2⟩⟩
  intro ht hsq
  exact hne ((hclass.1 hsq).symm.trans ht)

/-- The exact reduced threshold with `C = 0`, restricted to degrees
below 3000, for the half-integral case of Theorem C. -/
theorem half_classification_of_reduced_threshold_finite (ha : a.natAbs.Coprime 2)
    (hn : halfThreshold F a 0 ≤ n) (hn' : n < 3000) :
    let g := B ((a : F) / 2) n
    Irreducible g ∧ (image g = alt g ↔ CountField.criterion F a 2 n) ∧
      (image g = ⊤ ↔ ¬CountField.criterion F a 2 n) := by
  obtain ⟨habs, _, hF⟩ := halfThreshold_spec F hn
  have ha' : a ≠ 0 := fun hz ↦ nonintegral ha (by decide) (hz.symm ▸ dvd_zero _)
  have hpos := Int.natAbs_pos.mpr ha'
  exact half_classification_finite F ha (by omega) hn' habs hF

end TaylorGalois.Binomial
