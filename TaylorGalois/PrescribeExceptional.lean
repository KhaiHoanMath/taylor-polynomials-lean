import TaylorGalois.PrescribeIsolated

/-!
# The pointed rows

In the pointed case the one excluded root is rational. Simplicity
excludes it from the complementary factor, so the transpositions on
the other roots prove irreducibility of that factor.
-/

noncomputable section
namespace TaylorGalois.Prescription
open Polynomial Equiv Specialization

variable {P : ℚ[X]} {q : ℚ} {S : Qbar → Prop}

theorem complement_irreducible (hs : P.Separable) (hd : 3 ≤ P.natDegree)
    (hr : P.IsRoot q) (hi : Isolated P q S) :
    ∃ Q : ℚ[X], Irreducible Q ∧ P = Q * (X - C q) := by
  obtain ⟨Q,he⟩ := dvd_iff_isRoot.mpr hr
  have hp : Q ≠ 0 := right_ne_zero_of_mul (he ▸ hs.ne_zero)
  have hq : ¬ Q.IsRoot q := by
    intro h
    obtain ⟨R,hR⟩ := dvd_iff_isRoot.mpr h
    exact not_isUnit_X_sub_C q (hs.squarefree _ ⟨R,by rw [he,hR,mul_assoc]⟩)
  have hdeg : 0 < Q.natDegree := by
    rw [he,natDegree_mul (monic_X_sub_C _).ne_zero hp,natDegree_X_sub_C] at hd
    omega
  have e (x : Qbar) (hx : Root Q x) : Root P x := by
    unfold Root at *
    rw [he,Polynomial.map_mul,eval_mul,hx,mul_zero]
  refine ⟨Q,irreducible_of_transitive (hs.of_dvd ⟨_,he.trans (mul_comm _ _)⟩)
    hdeg ?_,he.trans (mul_comm _ _)⟩
  intro x y hx hy
  obtain ⟨φ,hφ,_⟩ := hi x y (e _ hx) (by rintro rfl;exact hq (root_rational.mp hx))
    (e _ hy) (by rintro rfl;exact hq (root_rational.mp hy))
  exact ⟨φ,(hφ _ (e _ hx)).trans (swap_apply_left _ _)⟩

namespace SwapRealization
variable {a : ℕ → ℚ} {B : Set ℕ} {ε : ℕ → ℝ} {n : ℕ} {u : ℕ → ℕ}

theorem pointed_index (h : SwapRealization B ε a u) (hn : 3 ≤ n) (hB : n ∉ B) :
    0 < u (n-1) ∧ (trunc a n).IsRoot (-(u (n-1):ℚ)) := by
  have h' := h.pointed (n-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h'
  exact h' ⟨hn,hB⟩

theorem complementary (h : SwapRealization B ε a u) (hn : 3 ≤ n) (hB : n ∉ B) :
    Complement a n := by
  obtain ⟨hu,hr⟩ := h.pointed_index hn hB
  obtain ⟨_,hi⟩ := h.full_isolated (by omega : 2 ≤ n)
  exact ⟨_,hu,complement_irreducible (h.separable _ _) (by rw [trunc,h.degree];omega) hr hi⟩

/-- The group on the section roots is the full stabilizer of its
distinguished rational root. -/
theorem pointed_symmetric (h : SwapRealization B ε a u) (hn : 3 ≤ n) (hB : n ∉ B) :
    ∃ x : (trunc a n).rootSet Qbar, (x:Qbar) = -(u (n-1):Qbar) ∧
      (Gal.galActionHom (trunc a n) Qbar).range =
        MulAction.stabilizer (Perm ((trunc a n).rootSet Qbar)) x := by
  obtain ⟨_,hr⟩ := h.pointed_index hn hB
  obtain ⟨_,hi⟩ := h.full_isolated (by omega : 2 ≤ n)
  let x : (trunc a n).rootSet Qbar :=
    ⟨((-(u (n-1):ℚ):ℚ):Qbar),mem_roots_iff.mpr
      ⟨(h.separable _ _).ne_zero,root_rational.mpr hr⟩⟩
  exact ⟨x,by simp [x],hi.stabilizer rfl⟩

theorem factors (h : SwapRealization B ε a u) : FactorRealization B ε a := by
  refine ⟨⟨h.start,h.pos,h.bounds,?_⟩,fun n hn => h.stages n (by omega),
    h.proper_irreducible,fun n hn hB => h.complementary hn hB⟩
  intro n hn
  refine ⟨?_,fun h₁ h₂ => (h.complementary h₁ h₂).has_root⟩
  intro hB r hr
  by_cases h₀ : r = 0
  · subst r
    rw [Nat.sub_zero]
    exact h.ordinary_irreducible hn hB
  exact h.proper_irreducible _ _ (by omega) (by omega)

end SwapRealization
end TaylorGalois.Prescription
