import TaylorGalois.PrescribePoly

/-! # Checked polynomial division and equality at an algebraic number -/

namespace TaylorGalois.Prescription.Effective
open Polynomial Finset Specialization

def cancelLeading (D f : ℚ[X]) :=
  minus f (times D (mono (f.natDegree - D.natDegree) f.leadingCoeff))

def dividesAux (D : ℚ[X]) : ℕ → ℚ[X] → Bool
  | 0, f => decide (f = rat 0)
  | n+1, f => if f = rat 0 then true else
      if f.natDegree < D.natDegree then false else dividesAux D n (cancelLeading D f)

def divides (D f : ℚ[X]) := dividesAux D (f.natDegree+1) f

theorem dividesAux_iff {D : ℚ[X]} (hD : D.Monic) (n : ℕ) (f : ℚ[X])
    (hn : f ≠ 0 → f.natDegree < n) : dividesAux D n f = true ↔ D ∣ f := by
  induction n generalizing f with
  | zero =>
    have h : f = 0 := by by_contra h;exact Nat.not_lt_zero _ (hn h)
    simp [dividesAux,h]
  | succ n ih =>
    by_cases h : f = 0
    · simp [dividesAux,h]
    simp only [dividesAux,rat_eq,map_zero,if_neg h]
    by_cases hd : f.natDegree < D.natDegree
    · rw [if_pos hd]
      exact iff_of_false (by decide) (fun hdvd => not_le_of_gt hd (natDegree_le_of_dvd hdvd h))
    rw [if_neg hd,ih]
    · simp only [cancelLeading,minus_eq,times_eq]
      exact dvd_sub_left (dvd_mul_right ..)
    · intro he
      have he' : (cancelLeading D f).degree < f.degree := by
        rw [cancelLeading,minus_eq,times_eq,mono_eq]
        apply div_wf_lemma _ hD
        refine ⟨?_,h⟩
        rw [degree_eq_natDegree h,degree_eq_natDegree hD.ne_zero]
        exact_mod_cast le_of_not_gt hd
      rw [degree_eq_natDegree he,degree_eq_natDegree h] at he'
      have hs : (cancelLeading D f).natDegree < f.natDegree := by exact_mod_cast he'
      have := hn h
      omega

theorem divides_iff {D : ℚ[X]} (hD : D.Monic) (f : ℚ[X]) :
    divides D f = true ↔ D ∣ f := dividesAux_iff hD _ _ (by intros;omega)

/-- The reduction test for an algebraic relation with minimal polynomial M. -/
def same (M f g : ℚ[X]) : Prop := divides M (minus f g) = true

instance (M f g : ℚ[X]) : Decidable (same M f g) := inferInstanceAs
  (Decidable (divides M (minus f g) = true))

structure Model (M : ℚ[X]) (α : Qbar) : Prop where
  monic : M.Monic
  root : Root M α
  equation : ∀ f : ℚ[X], M ∣ f ↔ aeval α f = 0
  lift : ∀ β : Qbar, Root M β → ∃ φ : AutQ, φ α = β

variable {M : ℚ[X]} {α : Qbar}

theorem Model.same_iff (h : Model M α) (f g : ℚ[X]) :
    same M f g ↔ aeval α f = aeval α g := by
  rw [same,divides_iff h.monic,h.equation,minus_eq,map_sub,sub_eq_zero]

theorem root_iff (f : ℚ[X]) (x : Qbar) : Root f x ↔ aeval x f = 0 := by
  rw [Root,aeval_def,eval_map]

theorem Model.root_iff (h : Model M α) (P f : ℚ[X]) :
    same M (compose P f) (rat 0) ↔ Root P (aeval α f) := by
  rw [h.same_iff,rat_eq,map_zero,map_zero,compose_eq,aeval_comp,Effective.root_iff]

end TaylorGalois.Prescription.Effective
