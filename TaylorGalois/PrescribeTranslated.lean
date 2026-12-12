import TaylorGalois.PrescribeScale
import TaylorGalois.PrescribeBranches

/-!
# Arithmetic of the translated and pointed families

The diagonal factor is selected precisely in the pointed case.
After the change of variables that factor is integral and constant
in the parameter, so polynomial division preserves integrality.
-/

noncomputable section
namespace TaylorGalois.Prescription.Specialization
open Polynomial Filter Topology Finset

variable {K : Type*} [Field K] {g h : K[X]} {p m : ℕ} {L t : K}
    {b : Prop} [Decidable b]

def diagonal (b : Prop) [Decidable b] (z : K) : K[X] := if b then X - C z else 1

def translated (g h : K[X]) (b : Prop) [Decidable b] (p : ℕ) (t : K) : K[X] :=
  (g - C (h.eval (-(t⁻¹^p)))) /ₘ diagonal b (-(t⁻¹^p))

theorem diagonal_monic (b : Prop) [Decidable b] (z : K) : (diagonal b z).Monic := by
  by_cases hb : b
  · rw [diagonal,if_pos hb]
    exact monic_X_sub_C _
  · rw [diagonal,if_neg hb]
    exact monic_one

theorem diagonal_map {E : Type*} [Field E] (φ : K →+* E) (z : K) :
    (diagonal b z).map φ = diagonal b (φ z) := by
  by_cases hb : b <;> simp [diagonal,hb]

theorem translated_mul (hpt : b → h = g) :
    translated g h b p t * diagonal b (-(t⁻¹^p)) = g - C (h.eval (-(t⁻¹^p))) := by
  by_cases hb : b
  · rw [translated,diagonal,if_pos hb,mul_comm,mul_divByMonic_eq_iff_isRoot,IsRoot.def,
      eval_sub,eval_C,hpt hb,sub_self]
  · simp [translated,diagonal,hb,divByMonic_one]

theorem scaled_translated_mul (hpt : b → h = g ∧ m = p)
    (hb : m * g.natDegree = p * h.natDegree) (ht : t ≠ 0) :
    (translated g h b p t).scaleRoots (L*t^m) * diagonal b (-L) = scaled g h p m L t := by
  have he : (diagonal b (-(t⁻¹^p))).scaleRoots (L*t^m) = diagonal b (-L) := by
    by_cases hB : b
    · rw [diagonal,diagonal,if_pos hB,if_pos hB,X_sub_C_scaleRoots,(hpt hB).2]
      congr 2
      rw [inv_pow]
      field_simp
    · simp [diagonal,hB,one_scaleRoots]
  rw [← he,← mul_scaleRoots_of_noZeroDivisors,translated_mul (fun h => (hpt h).1),
    scaled_eq hb ht]

theorem irreducible_of_scale {P : K[X]} (s : K)
    (h : Irreducible (P.scaleRoots s)) : Irreducible P := by
  refine ⟨fun h' => h.not_isUnit ?_,fun a b he => ?_⟩
  · rwa [isUnit_iff_degree_eq_zero,degree_scaleRoots,← isUnit_iff_degree_eq_zero]
  · rw [he,mul_scaleRoots_of_noZeroDivisors] at h
    have hh := h.isUnit_or_isUnit (a:=a.scaleRoots s) (b:=b.scaleRoots s) rfl
    simpa only [isUnit_iff_degree_eq_zero,degree_scaleRoots] using hh

theorem integral_of_mul {P D : ℂ[X]} (hp : P.Monic) (hd : D.Monic)
    (hi : IntegralCoeffs (P * D)) (hD : IntegralCoeffs D) : IntegralCoeffs P := by
  obtain ⟨Q,hQ,he⟩ := integral_lift (hp.mul hd) hi
  obtain ⟨A,hA,ha⟩ := integral_lift hd hD
  have h : (Q /ₘ A).map (algebraMap ℤ ℂ) = P := by
    rw [map_divByMonic _ hA,he,ha,mul_comm,mul_divByMonic_cancel_left _ hd]
  rw [← h]
  exact fun i => ⟨_,coeff_map _ _⟩

theorem diagonal_integral (b : Prop) [Decidable b] (L : ℕ) :
    IntegralCoeffs (diagonal b (-(L:ℂ))) := by
  have he : (if b then X - C (-(L:ℤ)) else (1:ℤ[X])).map (algebraMap ℤ ℂ) =
      diagonal b (-(L:ℂ)) := by
    by_cases h : b <;> simp [diagonal,h]
  rw [← he]
  exact fun i => ⟨_,coeff_map _ _⟩

theorem IrreducibleOverQ.of_map {P : ℚ[X]} (h : IrreducibleOverQ (P.map (algebraMap ℚ ℂ))) :
    Irreducible P := by
  obtain ⟨Q,hQ,he⟩ := h
  rwa [← Polynomial.map_injective _ (algebraMap ℚ ℂ).injective he]

theorem sparse_transfer {F : ℕ → ℂ[X]} {g h : ℚ[X]} {L : ℕ}
    (hpt : b → h = g ∧ m = p)
    (hb : m * g.natDegree = p * h.natDegree) (hg : g ≠ 0)
    (hf : ∀ᶠ k : ℕ in atTop, F k * diagonal b (-(L:ℂ)) =
      scaled (g.map (algebraMap ℚ ℂ)) (h.map (algebraMap ℚ ℂ)) p m L k)
    (hs : Sparse (fun k => ¬ IrreducibleOverQ (F k))) :
    Sparse (fun k : ℕ => ¬ Irreducible (translated g h b p k)) := by
  let φ := algebraMap ℚ ℂ
  have hi : Sparse (fun k : ℕ => ¬ (0 < k ∧ F k * diagonal b (-(L:ℂ)) =
      scaled (g.map φ) (h.map φ) p m L k)) := by
    exact sparse_of_eventually (by simpa using (eventually_gt_atTop 0).and hf)
  apply (hi.union hs).mono
  intro k hk
  refine or_iff_not_imp_left.mpr fun hh h => hk ?_
  obtain ⟨hk,he⟩ := not_not.mp hh
  have ht : (k:ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have he' := congrArg (Polynomial.map φ)
    (scaled_translated_mul (L:=(L:ℚ)) hpt hb ht)
  rw [Polynomial.map_mul,diagonal_map,scaled_map φ hg,map_neg,map_natCast,map_natCast,
    ← he] at he'
  rw [← mul_right_cancel₀ (diagonal_monic _ _).ne_zero he'] at h
  exact irreducible_of_scale _ h.of_map

/-- Distinctness follows from separation of every pair of branches. -/
theorem eventually_injective {ι : Type*} {x : ι → ℕ → ℂ} {I : Finset ι}
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Tendsto (fun k => ‖x i k - x j k‖) atTop atTop) :
    ∀ᶠ k in atTop, Set.InjOn (fun i => x i k) I := by
  have h : ∀ᶠ k in atTop, ∀ i ∈ I, ∀ j ∈ I, x i k = x j k → i = j := by
    refine (eventually_all_finset _).mpr fun i hi => (eventually_all_finset _).mpr fun j hj => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    filter_upwards [(hd i hi j hj hij).eventually (eventually_gt_atTop 0)] with k hk
    intro e
    simp [e] at hk
  exact h.mono fun _ hk _ hi _ hj => hk _ hi _ hj

end TaylorGalois.Prescription.Specialization
