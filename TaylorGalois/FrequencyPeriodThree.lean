import TaylorGalois.FrequencyPeriod

/-!
# The degree-three endpoint of the period-two family

The alternating action on at least three roots is transitive. A proper
nonconstant rational divisor therefore excludes alternating containment.
This also handles the cubic odd section omitted by the degree-four
equivariant-map argument.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 500000
namespace TaylorGalois.Frequency.Period
open Polynomial Finset Filter Topology MulAction
open scoped Classical

theorem not_alt_of_proper_divisor {p g : ℚ[X]} (hp : p.Separable)
    (hpdeg : 3 ≤ p.natDegree) (hgpos : 0 < g.natDegree)
    (hglt : g.natDegree < p.natDegree) (hdiv : g ∣ p) :
    ¬ Central.alt p ≤ Central.image p := by
  let E := p.SplittingField
  let : Normal ℚ E := SplittingField.instNormal p
  let : Fact ((p.map (algebraMap ℚ E)).Splits) := ⟨SplittingField.splits p⟩
  have hgs : (g.map (algebraMap ℚ E)).Splits :=
    (SplittingField.splits p).of_dvd (by simpa using hp.ne_zero)
      (_root_.map_dvd (Polynomial.mapRingHom (algebraMap ℚ E)) hdiv)
  have hgc := card_rootSet_eq_natDegree (K := E) (hp.of_dvd hdiv) hgs
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp
    (hgc.symm ▸ hgpos : 0 < Fintype.card (g.rootSet E))
  have hgp : g.rootSet E ⊆ p.rootSet E := by
    intro z hz
    rw [mem_rootSet_of_ne hp.ne_zero]
    have hh := aeval_dvd (x := z) hdiv
    rw [aeval_eq_zero_of_mem_rootSet hz] at hh
    exact zero_dvd_iff.mp hh
  have hcard : 3 ≤ Nat.card (p.rootSet E) := by
    rw [Nat.card_eq_fintype_card,card_rootSet_eq_natDegree (K := E) hp Fact.out]
    exact hpdeg
  let := alternatingGroup.isPretransitive_of_three_le_card (p.rootSet E) hcard
  intro hA
  change alternatingGroup (p.rootSet E) ≤ (Gal.galActionHom p E).range at hA
  have hsub : p.rootSet E ⊆ g.rootSet E := by
    intro z hz
    let x' : p.rootSet E := ⟨x.val,hgp x.property⟩
    obtain ⟨u,hu⟩ := exists_smul_eq (alternatingGroup (p.rootSet E)) x' ⟨z,hz⟩
    change u.val x' = ⟨z,hz⟩ at hu
    obtain ⟨σ,hσ⟩ := hA u.property
    obtain ⟨γ,rfl⟩ := Gal.restrict_surjective p E σ
    have hγ : (u.val x').val = γ x.val := by
      rw [←hσ,Gal.galActionHom_restrict]
    have he : γ x.val = z := hγ.symm.trans (congrArg Subtype.val hu)
    exact he ▸ (rootSet_mapsTo γ.toAlgHom x.property)
  have hle := (Set.ncard_le_ncard hsub).trans (ncard_rootSet_le g E)
  rw [←Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree (K := E) hp Fact.out] at hle
  exact hglt.not_ge hle

theorem cubic_other {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    3 ∈ other (sectionPoly a b c) := by
  apply other_of_not_alt
  intro hp
  have hg : (C a+C b*X : ℚ[X]).natDegree = 1 := by
    rw [natDegree_C_add,natDegree_C_mul_X b hb]
  apply not_alt_of_proper_divisor hp
    (by rw [degree ha hb hc]) (by rw [hg]; decide)
    (by rw [hg,degree ha hb hc]; decide)
  exact ⟨geo (C c*X^2) 2,by simpa using odd_factorization a b c 1⟩

/-- The exact all-degree assertion of Proposition `period2`. -/
theorem all_other_of_three_le {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {n : ℕ} (hn : 3 ≤ n) : n ∈ other (sectionPoly a b c) := by
  rcases eq_or_lt_of_le hn with rfl | hn
  · exact cubic_other ha hb hc
  · exact all_other ha hb hc (by omega)

end TaylorGalois.Frequency.Period
