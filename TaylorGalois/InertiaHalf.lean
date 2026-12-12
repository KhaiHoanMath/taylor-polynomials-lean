import TaylorGalois.InertiaHalfRows
import TaylorGalois.InertiaHalfSix
import TaylorGalois.ReciprocalPositive
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The unweighted reciprocal half-integral series in every degree

For Hₙ the exceptional small degrees are resolved by translated Newton
edges and the Frobenius computation at 17. Irreducibility over the
normal closure of the ground field transfers alternating containment.
In degree two modulo four there are no real roots, so the sign of
complex conjugation gives the full symmetric group over the rationals.
-/

open Polynomial Equiv Equiv.Perm IntermediateField
open scoped Classical

namespace TaylorGalois.Reciprocal.Half
open Central Inertia PrimeSupply

variable {n : ℕ}

theorem ones (n : ℕ) : Admissible n (fun _ => 1) := by simp [Admissible]

theorem section_rat (n : ℕ) : sectionF ℚ n (fun _ => 1) = H n := by
  rw [sectionF, show Rat.castHom ℚ = RingHom.id ℚ from Subsingleton.elim _ _, Polynomial.map_id]

theorem alternating_rat (hn : 1 ≤ n) : alt (H n) ≤ image (H n) := by
  by_cases h : n = 6
  · subst n
    rw [Sextic.symmetric]
    exact le_top
  by_cases ht : n = 10 ∨ n = 12 ∨ n = 24
  · exact alternating_shift ht
  rw [← section_rat]
  exact alternating_regular hn (unramified_rat n) (ones n) (by omega)

theorem alternating_field (F : Type*) [Field F] [NumberField F]
    (hn : 1 ≤ n) (hf : UnramifiedAbove F n) :
    alt (sectionF F n (fun _ => 1)) ≤ image (sectionF F n (fun _ => 1)) := by
  by_cases hsmall : n < 5
  · exact alternating_regular hn hf (ones n) (by omega)
  let E := AlgebraicClosure F
  have : IsAlgClosure ℚ E := ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ F E⟩
  have : Nonempty (F →ₐ[ℚ] E) := ⟨IsScalarTower.toAlgHom ℚ F E⟩
  let M := ↥(normalClosure ℚ F E)
  have : IsNormalClosure ℚ F M := isNormalClosure_normalClosure ℚ F E
  have : Normal ℚ M := IsNormalClosure.normal (K := F)
  have : NumberField M := NumberField.of_module_finite ℚ M
  have hu : UnramifiedAbove M n := Places.unramified_above hf
  have hi : Irreducible ((H n).map (algebraMap ℚ M)) :=
    section_irreducible hn hu (ones n)
  exact (Transfer.iff_of_normal_extension (H n) F M (H_irreducible hn).separable
    (by rw [degree]; omega) hi).mpr (alternating_rat hn)

private theorem no_real_root (he : Even n) : IsEmpty ((H n).rootSet ℝ) := by
  obtain ⟨k,rfl⟩ := he
  rw [← two_mul]
  constructor
  intro z
  have hz := (mem_rootSet.mp z.property).2
  rw [← eval_map_algebraMap] at hz
  exact (half_positive z.val k).ne' hz

/-- Complex conjugation on the roots of a rational polynomial without
real zeros has sign (-1) to the power of half its degree. -/
theorem sign_no_real (f : ℚ[X]) (hs : f.Separable)
    (hr : IsEmpty (f.rootSet ℝ)) :
    ∃ σ ∈ image f, sign σ = (-1)^(f.natDegree/2) := by
  let : Fact ((f.map (algebraMap ℚ ℂ)).Splits) := Gal.splits_ℚ_ℂ
  let g := Gal.restrict f ℂ (Complex.conjAe.restrictScalars ℚ)
  let σ := Gal.galActionHom f ℂ g
  have h₂ : σ ^ 2 = 1 := by
    unfold σ g
    rw [← map_pow, ← map_pow,
      show AlgEquiv.restrictScalars ℚ Complex.conjAe ^ 2 = 1 from
        AlgEquiv.ext Complex.conj_conj, map_one, map_one]
  have hc : Fintype.card (f.rootSet ℂ) = σ.support.card := by
    have h := Gal.card_complex_roots_eq_card_real_add_card_not_gal_inv f
    rwa [Set.toFinset_card,Set.toFinset_card,(show Fintype.card (f.rootSet ℝ) = 0 from Fintype.card_eq_zero),zero_add] at h
  have hd := card_rootSet_eq_natDegree (K:=ℂ) hs (Gal.splits_ℚ_ℂ (p:=f)).out
  have hsign : sign σ = (-1)^(f.natDegree/2) := by
    rw [sign_of_pow_two_eq_one h₂,σ.card_fixedPoints,σ.sum_cycleType,← hc,
      Nat.sub_self, Nat.sub_zero, hd]
  refine ⟨_,⟨g,rfl⟩,?_⟩
  let t := MulAction.toPermHom f.Gal (f.rootSet f.SplittingField) g
  let : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  exact (sign_permCongr (Gal.rootsEquivRoots f f.SplittingField) t).trans
    ((sign_permCongr (Gal.rootsEquivRoots f ℂ) t).symm.trans hsign)

/-- Over the rationals the unweighted sections have symmetric group
whenever the degree is not divisible by four. -/
theorem symmetric_rat (h : ¬ 4 ∣ n) : image (H n) = ⊤ := by
  rcases Nat.even_or_odd n with he | ho
  · have hn : 1 ≤ n := by omega
    obtain ⟨σ,hσ,hs⟩ := sign_no_real (H n) (H_irreducible hn).separable (no_real_root he)
    apply symmetric_of_alternating_of_odd (alternating_rat hn) hσ
    rw [hs,degree]
    apply Odd.neg_one_pow
    obtain ⟨k,hk⟩ := he
    exact ⟨k/2, by omega⟩
  rw [← section_rat]
  exact symmetric_odd (unramified_rat n) (ones n) ho

/-- The complete unweighted corollary of §4.7. -/
theorem all_degrees (F : Type*) [Field F] [NumberField F] (hn : ramificationBound F ≤ n) :
    let f := (H n).map (Rat.castHom F)
    Irreducible f ∧ alt f ≤ image f ∧ (Odd n → image f = ⊤) ∧
      (¬ 4 ∣ n → image (H n) = ⊤) := by
  have h₁ := (ramificationBound_spec F).1.trans hn
  have hf : UnramifiedAbove F n :=
    fun p hp hl => (ramificationBound_spec F).2 p hp (hn.trans_lt hl)
  exact ⟨section_irreducible h₁ hf (ones n),alternating_field F h₁ hf,
    symmetric_odd hf (ones n),symmetric_rat⟩

end TaylorGalois.Reciprocal.Half
