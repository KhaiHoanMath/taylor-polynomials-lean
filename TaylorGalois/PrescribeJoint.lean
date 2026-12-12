import TaylorGalois.PrescribeDisjoint

/-!
# Joint linear disjointness for all segments

Remove any pair with maximal upper endpoint. All the remaining roots,
including those at this same endpoint, are fixed by its isolated lifts.
-/

noncomputable section
namespace TaylorGalois.Prescription
open Polynomial Finset Specialization

/-- A segment indexed by the two endpoints, as in the manuscript. -/
def block (a : ℕ → ℚ) (i : ℕ × ℕ) : ℚ[X] := segment a i.1 (i.2-i.1)

/-- Its splitting field inside the common algebraic closure. -/
abbrev K (a : ℕ → ℚ) (i : ℕ × ℕ) := rootField (block a i)

namespace SwapRealization
variable {a : ℕ → ℚ} {B : Set ℕ} {ε : ℕ → ℝ} {u : ℕ → ℕ}

theorem block_ne_zero (h : SwapRealization B ε a u) (i : ℕ × ℕ) :
    block a i ≠ 0 := (h.separable _ _).ne_zero

theorem joint_card (h : SwapRealization B ε a u) (I : Finset (ℕ × ℕ))
    (hi : ∀ i ∈ I, i.1+2 ≤ i.2) :
    Nat.card (∏ i ∈ I, block a i).Gal = ∏ i ∈ I, Nat.card (block a i).Gal := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|hne
    · rw [prod_empty,prod_empty,← rootField_degree,rootField_one,IntermediateField.finrank_bot]
    obtain ⟨⟨r,s⟩,hm,hmax⟩ := I.exists_max_image Prod.snd hne
    let J := I.erase (r,s)
    have hsub : J ⊂ I := erase_ssubset hm
    have hj (i) (hij : i ∈ J) := hi i (hsub.1 hij)
    have hs : r+2 ≤ s := hi _ hm
    let i : Fin (s-1) := ⟨r,by omega⟩
    have hprev : ∀ z, Root (∏ j ∈ J, block a j) z → previous a (s-1) i z := by
      intro z hz
      rw [Root,Polynomial.map_prod,eval_prod,prod_eq_zero_iff] at hz
      obtain ⟨⟨r',s'⟩,hj',hz'⟩ := hz
      have hm' : s' ≤ s := hmax _ (hsub.1 hj')
      have hneq : (r',s') ≠ (r,s) := (mem_erase.mp hj').1
      exact ⟨r',s',hj _ hj',by omega,by simpa [i,Nat.sub_add_cancel (by omega : 1 ≤ s)] using hneq,hz'⟩
    have hIso : Isolated (block a (r,s)) (omitted i (u (s-1))) (previous a (s-1) i) := by
      have e := h.isolated i
      rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at e
      exact e
    have hp := gal_card_mul (h.block_ne_zero (r,s))
      (prod_ne_zero_iff.mpr (fun j (_ : j ∈ J) => h.block_ne_zero j)) hIso hprev
    rw [← I.mul_prod_erase _ hm,← I.mul_prod_erase (fun j => Nat.card (block a j).Gal) hm,
      hp,ih J hsub hj]

/-- The degree of every finite compositum is the product of the degrees. -/
theorem jointly_disjoint (h : SwapRealization B ε a u) (I : Finset (ℕ × ℕ))
    (hi : ∀ i ∈ I, i.1+2 ≤ i.2) :
    Module.finrank ℚ ↥(⨆ i ∈ I, K a i) = ∏ i ∈ I, Module.finrank ℚ (K a i) := by
  unfold K
  rw [← rootField_prod I _ h.block_ne_zero,rootField_degree,h.joint_card I hi]
  exact prod_congr rfl fun i _ => (rootField_degree _).symm

end SwapRealization
end TaylorGalois.Prescription
