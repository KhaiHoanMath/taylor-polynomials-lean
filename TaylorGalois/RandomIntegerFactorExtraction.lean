import TaylorGalois.RandomRationalFactors

/-!
# Extracting a monic irreducible integer factor

A nonconstant monic integer divisor contains a monic integer divisor which
is irreducible over the rationals. The degree can only decrease. This connects
small-factor probability events to arbitrary reducibility witnesses.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped Classical

/-- A nonconstant monic integer polynomial has a monic rationally irreducible
integer divisor, of no greater degree. -/
theorem exists_monic_irreducible_integral_factor {f : ℤ[X]} (hm : f.Monic)
    (hpos : 0<f.natDegree) :
    ∃ J : ℤ[X], J.Monic ∧ Irreducible (J.map (Int.castRingHom ℚ)) ∧
      J.natDegree≤f.natDegree ∧ J ∣ f := by
  suffices ∀ d : ℕ, ∀ f : ℤ[X], f.natDegree=d → f.Monic → 0<d →
      ∃ J : ℤ[X], J.Monic ∧ Irreducible (J.map (Int.castRingHom ℚ)) ∧
        J.natDegree≤f.natDegree ∧ J ∣ f from this _ f rfl hm hpos
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro f hd hm hpos
    by_cases hi : Irreducible (f.map (Int.castRingHom ℚ))
    · exact ⟨f,hm,hi,le_rfl,dvd_refl f⟩
    have hf1 : f≠1 := by
      intro he
      have hh : f.natDegree=0 := by simp [he]
      omega
    have hni : ¬Irreducible f := fun hf =>
      hi ((IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hf)
    rw [hm.irreducible_iff_lt_natDegree_lt hf1] at hni
    push Not at hni
    obtain ⟨g,hg,hdeg,hdiv⟩ := hni
    have hgpos := (mem_Ioc.mp hdeg).1
    have hglt : g.natDegree<d := by
      have hhalf : d/2<d := Nat.div_lt_self hpos (by decide)
      have hgd := (mem_Ioc.mp hdeg).2
      omega
    obtain ⟨J,hJ,hJi,hJd,hJg⟩ := ih g.natDegree hglt g rfl hg hgpos
    exact ⟨J,hJ,hJi,hJd.trans (natDegree_le_of_dvd hdiv hm.ne_zero),hJg.trans hdiv⟩

end TaylorGalois.RandomPolynomial
