import TaylorGalois.HalfBlockConclusions
import TaylorGalois.HalfFiniteBinomial

/-! # Half-integral binomial classification through degree 1,036,784 -/

namespace TaylorGalois.Binomial
open PrimeSupply Reciprocal Polynomial Central
open scoped Classical

variable (F : Type*) [Field F] [NumberField F] {a : ℤ} {n : ℕ}

/-- Alternating containment and odd-degree symmetry on the entire
checked half-integral degree range. -/
theorem half_group_checked (ha : a.natAbs.Coprime 2)
    (hn : 100 ≤ n) (hn' : n ≤ 1036784) (habs : 100*a.natAbs ≤ n)
    (hF : UnramifiedAbove F n) :
    let g := B ((a : F)/2) n
    Irreducible g ∧ alt g ≤ image g ∧ (Odd n → image g = ⊤) := by
  by_cases hsmall : n < 3000
  · exact half_group_finite F ha hn hsmall habs hF
  obtain ⟨L, U, hL, hLn, hnU, ⟨D⟩⟩ := Primes.HalfBlock.covering n (by omega) hn'
  obtain ⟨⟨j, k, ⟨p, wp, _, _, _⟩, ⟨q, wq, _, _, _⟩, hne, hsum⟩, ht⟩ :=
    half_supply_of_block D (E := ∅) (J := 0) hL hLn hnU ha habs
      (by simpa using D.two) (by omega)
  have hnd := nonintegral ha (by decide : 2 ≤ 2)
  have hi := irreducible_B_field_of_witnesses F (by decide : 2 ≠ 0) hnd wp wq hne hsum hF
  have hd := natDegree_B (admissible_rat F (by decide : 2 ≠ 0) hnd) n
  refine ⟨hi, Inertia.Types.large_image ?_ hi hd (by omega)⟩
  apply ht.mono
  rintro i ⟨z, wz, _, _, _⟩
  exact Inertia.binomial_cycles (by decide) hnd wz (hF z wz.prime wz.large)

/-- Both directions of the square-class classification at the checked
reduced cutoff, with no additional large-degree premise. -/
theorem half_classification_checked (ha : a.natAbs.Coprime 2)
    (hn : 100 ≤ n) (hn' : n ≤ 1036784) (habs : 100*a.natAbs ≤ n)
    (hF : UnramifiedAbove F n) :
    let g := B ((a : F)/2) n
    Irreducible g ∧ (image g = alt g ↔ CountField.criterion F a 2 n) ∧
      (image g = ⊤ ↔ ¬CountField.criterion F a 2 n) := by
  obtain ⟨hi, hg, ho⟩ := half_group_checked F ha hn hn' habs hF
  let g := B ((a : F)/2) n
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

/-- The exact half-integral appendix threshold with zero margin,
through the last degree covered by the finite certificates. -/
theorem half_classification_of_reduced_threshold_checked (ha : a.natAbs.Coprime 2)
    (hn : halfThreshold F a 0 ≤ n) (hn' : n ≤ 1036784) :
    let g := B ((a : F)/2) n
    Irreducible g ∧ (image g = alt g ↔ CountField.criterion F a 2 n) ∧
      (image g = ⊤ ↔ ¬CountField.criterion F a 2 n) := by
  obtain ⟨habs, _, hF⟩ := halfThreshold_spec F hn
  have ha' : a ≠ 0 := fun hz ↦ nonintegral ha (by decide) (hz.symm ▸ dvd_zero _)
  have hpos := Int.natAbs_pos.mpr ha'
  exact half_classification_checked F ha (by omega) hn' habs hF

end TaylorGalois.Binomial
