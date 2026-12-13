import TaylorGalois.PermutationMerging
import TaylorGalois.FrobCycle
import Mathlib.FieldTheory.Finite.Extension

/-! # Irreducible factor degrees are exact residue Frobenius periods -/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.RandomPolynomial
open Polynomial Function
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [Algebra (ZMod p) k]

omit [Fact p.Prime] [Algebra (ZMod p) k] in
theorem frobenius_iterate (x : k) (n : ℕ) :
    (fun y : k => y^p)^[n] x = x^(p^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,←pow_mul,pow_succ]

/-- No choice of root changes the Frobenius period of an irreducible factor. -/
theorem frobenius_period_irreducible {D : (ZMod p)[X]}
    (hD : Irreducible D) {x : k} (hx : aeval x D = 0) :
    minimalPeriod (fun y : k => y^p) x = D.natDegree := by
  have hper (n : ℕ) : IsPeriodicPt (fun y : k => y^p) n x ↔ D.natDegree ∣ n := by
    rw [hD.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X,
      ←hD.dvd_iff_aeval_eq_zero hx,Nat.card_zmod]
    change (fun y : k => y^p)^[n] x = x ↔ _
    rw [frobenius_iterate]
    simp only [map_sub,map_pow,aeval_X,sub_eq_zero]
  apply Nat.dvd_antisymm
  · exact isPeriodicPt_iff_minimalPeriod_dvd.mp ((hper _).mpr (dvd_refl _))
  · exact (hper _).mp (isPeriodicPt_minimalPeriod _ _)

/-- Every lifted cycle over a root of an irreducible factor has length
the factor degree times a positive integer bounded by the reduction fiber. -/
theorem frobenius_cycle_multiplier {α : Type*} [Fintype α]
    (σ : Equiv.Perm α) (r : α → k) (hf : ∀ i, r (σ i) = r i^p)
    {D : (ZMod p)[X]} (hD : Irreducible D) (a : α)
    (ha : aeval (r a) D = 0) :
    ∃ m : ℕ, 0 < m ∧ m ≤ Nat.card {x : α // r x = r a} ∧
      minimalPeriod σ a = D.natDegree*m := by
  simpa only [frobenius_period_irreducible hD ha] using
    PermutationMerging.period_multiplier σ (fun y : k => y^p) r hf a

end TaylorGalois.RandomPolynomial
