import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.Push

/-!
# Rational factors and simultaneous finite reductions

A reducible monic integer polynomial of degree at least two has a monic
integer divisor of degree between one and half its degree. The same
divisor can be reduced in any family of fields, preserving its degree
and divisibility in every coordinate.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped Classical

theorem exists_monic_small_integral_factor {f : ℤ[X]} (hm : f.Monic)
    (hn : 2 ≤ f.natDegree)
    (hred : ¬ Irreducible (f.map (algebraMap ℤ ℚ))) :
    ∃ d ∈ Icc 1 (f.natDegree/2), ∃ g : ℤ[X],
      g.Monic ∧ g.natDegree = d ∧ g ∣ f := by
  have hf1 : f ≠ 1 := by
    intro h
    simp [h] at hn
  have hni : ¬ Irreducible f := fun h =>
    hred ((IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp h)
  rw [hm.irreducible_iff_lt_natDegree_lt hf1] at hni
  push Not at hni
  obtain ⟨g,hg,hdeg,hdiv⟩ := hni
  exact ⟨g.natDegree,mem_Icc.mpr
    ⟨Nat.succ_le_iff.mpr (mem_Ioc.mp hdeg).1,(mem_Ioc.mp hdeg).2⟩,
    g,hg,rfl,hdiv⟩

/-- The factor degree is common to every reduction; the reductions need not
be independent, and the index family need not be finite. -/
theorem exists_simultaneous_monic_small_factor {f : ℤ[X]} (hm : f.Monic)
    (hn : 2 ≤ f.natDegree)
    (hred : ¬ Irreducible (f.map (algebraMap ℤ ℚ)))
    {I : Type*} (F : I → Type*) [∀ i, Field (F i)] :
    ∃ d ∈ Icc 1 (f.natDegree/2), ∀ i, ∃ g : (F i)[X],
      g.Monic ∧ g.natDegree = d ∧ g ∣ f.map (Int.castRingHom (F i)) := by
  obtain ⟨d,hd,g,hg,hdeg,hdiv⟩ := exists_monic_small_integral_factor hm hn hred
  refine ⟨d,hd,fun i => ⟨g.map (Int.castRingHom (F i)),hg.map _,?_,?_⟩⟩
  · exact (hg.natDegree_map _).trans hdeg
  · exact _root_.map_dvd (Polynomial.mapRingHom (Int.castRingHom (F i))) hdiv

end TaylorGalois.RandomPolynomial
