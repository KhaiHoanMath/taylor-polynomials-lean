import TaylorGalois.FactorialMittag
import TaylorGalois.FactorialAlternating

/-!
# Alternating containment from the Mittag--Leffler edges

These theorems isolate the geometric and base-extension parts of the
Mittag--Leffler proposition. Rational irreducibility is explicit; the
Allen--Filaseta arithmetic criterion is a separate required input.
-/

noncomputable section
namespace TaylorGalois.Mittag
open Polynomial NumberField Reciprocal Central IntermediateField Factorial Tail
open scoped Classical

variable {p m s n B : ℕ} {b : ℕ → ℤ}

/-- A prime-denominator edge supplies the alternating group over every
number field satisfying the manuscript's degree-or-ramification bound. -/
theorem alternating_field_of_edge (F : Type*) [Field F] [NumberField F]
    {f : ℚ[X]} (hi : Irreducible f) (h0 : f.coeff 0 ≠ 0)
    (hp : p.Prime) (hm : 0 < m) (hmp : m < p)
    (hl : f.natDegree < 2*p) (hu : p+3 ≤ f.natDegree)
    (hF : baseBound F ≤ f.natDegree) {l r : ℕ} {w : ℤ}
    (h : WeightInterval (@pOrder p ⟨hp⟩) (a := p) (b := m) f l r w)
    (hlr : l < r) :
    alt (f.map (algebraMap ℚ F)) ≤ image (f.map (algebraMap ℚ F)) := by
  let : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  have ha : alt f ≤ image f :=
    (gal_alternating_iff_large_prime_dvd (E := f.SplittingField) f hi hi.separable hp hl hu).mpr
      (edge_prime_dvd_order hp hm hmp h0 h hlr)
  have hn5 : 5 ≤ f.natDegree := by have := hp.two_le; omega
  rcases min_le_iff.mp hF with hd | hR
  · exact alternating_base_change F f hi.separable hn5 (by omega) ha
  · let E := AlgebraicClosure F
    have : IsAlgClosure ℚ E := ⟨inferInstance,Algebra.IsAlgebraic.trans ℚ F E⟩
    have : Nonempty (F →ₐ[ℚ] E) := ⟨IsScalarTower.toAlgHom ℚ F E⟩
    let M := ↥(normalClosure ℚ F E)
    have : IsNormalClosure ℚ F M := isNormalClosure_normalClosure ℚ F E
    have : Normal ℚ M := IsNormalClosure.normal (K := F)
    have : NumberField M := NumberField.of_module_finite ℚ M
    have hFM : ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 M), (p : 𝓞 M) ∉ P.asIdeal ^ 2 :=
      Places.unramified_normalClosure hp ((PrimeSupply.ramificationBound_spec F).2 p hp (by omega))
    have hd := edge_prime_dvd_relative M hp hm hmp h0 h hlr hFM
    have hc : 1 < Nat.card (f.map (algebraMap ℚ M)).Gal :=
      hp.one_lt.trans_le (Nat.le_of_dvd Nat.card_pos hd)
    exact Transfer.ascent_via_normal_nontrivial f F M hi.separable hn5 hc ha

/-- The first family's alternating implication at the exact stated cutoff.
The elementary three-prime Bertrand window suffices for this edge. -/
theorem first_alternating_field (F : Type*) [Field F] [NumberField F]
    (hb : Bounded B b) (hm : 0 < m) (hn : 50 ≤ n) (hmn : 4*m ≤ n)
    (hBn : 2*B ≤ n) (hF : baseBound F ≤ n)
    (hi : Irreducible (sectionPoly m 0 n b)) :
    alt ((sectionPoly m 0 n b).map (algebraMap ℚ F)) ≤
      image ((sectionPoly m 0 n b).map (algebraMap ℚ F)) := by
  obtain ⟨p,hp,hl,hu⟩ := Factorial.jordan_prime hn
  have hmp : m < p := by omega
  have hsq : m*n < p^2 := by
    have h₁ := Nat.mul_lt_mul_of_pos_left hl hm
    have h₂ := Nat.mul_le_mul_right p (show 2*m ≤ p by omega)
    nlinarith
  apply alternating_field_of_edge F hi (sectionPoly_coeff_ne hb.nonzero (Nat.zero_le _))
    hp hm hmp
  · rw [sectionPoly_degree hb.nonzero]; exact hl
  · rw [sectionPoly_degree hb.nonzero]; exact hu
  · rw [sectionPoly_degree hb.nonzero]; exact hF
  · exact first_edge hp hb (by omega) hm hmp (by omega) hl hsq
  · exact hp.pos

/-- The shifted family has the same conclusion whenever a prime is in the
explicit narrower interval required by its internal edge. -/
theorem second_alternating_field_of_prime (F : Type*) [Field F] [NumberField F]
    (hb : Bounded B b) (hm : 2 ≤ m) (hp : p.Prime) (hBp : B < p) (hmp : m < p)
    (hl : n < 2*p) (hu : p+3 ≤ n) (hsq : m*n+1 < p^2)
    (hclose : (2*m-1)*p < m*n) (hF : baseBound F ≤ n)
    (hi : Irreducible (sectionPoly m 1 n b)) :
    alt ((sectionPoly m 1 n b).map (algebraMap ℚ F)) ≤
      image ((sectionPoly m 1 n b).map (algebraMap ℚ F)) := by
  obtain ⟨j₀,hj⟩ := second_edge hp hb hBp hm hmp hl hsq hclose
  apply alternating_field_of_edge F hi (sectionPoly_coeff_ne hb.nonzero (Nat.zero_le _))
    hp (by omega : 0 < m) hmp
  · rw [sectionPoly_degree hb.nonzero]; exact hl
  · rw [sectionPoly_degree hb.nonzero]; exact hu
  · rw [sectionPoly_degree hb.nonzero]; exact hF
  · exact hj
  · exact Nat.lt_add_of_pos_right hp.pos

/-- Multiplier bound one is exactly the signed-coefficient condition. -/
theorem Bounded.one_signs (hb : Bounded 1 b) :
    Factorial.Signs (fun j => (b j : ℚ)) := by
  intro j
  change (b j : ℚ)=1 ∨ (b j : ℚ)=-1
  have habs : (b j).natAbs=(1 : ℤ).natAbs := by
    have hp := Int.natAbs_pos.mpr (hb.nonzero j)
    have hu := hb.bound j
    norm_num
    omega
  rcases Int.natAbs_eq_natAbs_iff.mp habs with h | h
  · left; exact_mod_cast h
  · right; exact_mod_cast h

theorem sectionPoly_step_one (n : ℕ) (b : ℕ → ℤ) :
    sectionPoly 1 0 n b=Factorial.sectionPoly 1 n (fun j => (b j : ℚ)) := by
  ext j
  simp [sectionPoly_coeff,Factorial.sectionPoly_coeff]

/-- The first Mittag--Leffler family with unit multipliers and step one
is irreducible in every positive degree. -/
theorem first_unit_irreducible (hb : Bounded 1 b) (hn : 0 < n) :
    Irreducible (sectionPoly 1 0 n b) := by
  rw [sectionPoly_step_one]
  exact Factorial.irreducible_of_coprime hb.one_signs (by decide) hn (by simp)

/-- This complete special case needs no external irreducibility input. -/
theorem first_unit_alternating_field (F : Type*) [Field F] [NumberField F]
    (hb : Bounded 1 b) (hn : 50 ≤ n) (hF : baseBound F ≤ n) :
    alt ((sectionPoly 1 0 n b).map (algebraMap ℚ F)) ≤
      image ((sectionPoly 1 0 n b).map (algebraMap ℚ F)) :=
  first_alternating_field F hb (by decide) hn (by omega) (by omega) hF
    (first_unit_irreducible hb (by omega))

end TaylorGalois.Mittag
