import TaylorGalois.MarksExpansion
import Mathlib.GroupTheory.Perm.Centralizer

/-!
# Full cycles as a rational combination of fixed-coset counts

A permutation which generates the same cyclic subgroup as a single cycle
is itself a single cycle of the same length. The corresponding indicator
therefore admits the mark expansion. For the full symmetric group the
coefficient sum is exactly `1/n`, by the count of full cycles.
-/

namespace TaylorGalois.Marks
open Equiv Equiv.Perm Subgroup Finset

variable {G β : Type*} [Group G] [Fintype β] [DecidableEq β]

private theorem singleton_of_zpowers {σ τ : Perm β} {n : ℕ}
    (h : zpowers σ = zpowers τ) (hc : σ.cycleType = {n}) : τ.cycleType = {n} := by
  obtain ⟨i,hi⟩ := mem_zpowers_iff.mp (show σ ∈ zpowers τ by rw [← h]; exact mem_zpowers _)
  obtain ⟨j,hj⟩ := mem_zpowers_iff.mp (show τ ∈ zpowers σ by rw [h]; exact mem_zpowers _)
  have hs : τ.support = σ.support :=
    Finset.Subset.antisymm (hj ▸ support_zpow_le σ j) (hi ▸ support_zpow_le τ i)
  have hσ : σ.IsCycle := card_cycleType_eq_one.mp (by rw [hc]; simp)
  have hτ : τ.IsCycle := IsCycle.of_zpow (n := i) (by rwa [hi]) (by rw [hi,hs])
  rwa [hτ.cycleType,hs,← hσ.cycleType]

/-- This invariance does not require a faithful permutation action. -/
theorem single_cycle_invariant (φ : G →* Perm β) (n : ℕ) :
    Invariant (fun x => if (φ x).cycleType = {n} then (1:ℚ) else 0) := by
  intro x y g hg
  have he := congrArg (fun H : Subgroup G => H.map φ) hg
  simp only [MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    map_mul, map_inv] at he
  have hi : (φ x).cycleType = {n} ↔ (φ y).cycleType = {n} := by
    rw [← cycleType_conj (τ := φ g) (σ := φ x)]
    exact ⟨singleton_of_zpowers he,singleton_of_zpowers he.symm⟩
  simp only [hi]

variable [Fintype G]

theorem full_cycle_mean (φ : G →* Perm β) (hφ : Function.Bijective φ)
    {n : ℕ} (hn : 2 ≤ n) (hc : Fintype.card β = n) :
    (∑ x : G, if (φ x).cycleType = {n} then (1:ℚ) else 0) / (Fintype.card G:ℚ) =
      1 / (n:ℚ) := by
  let e := Equiv.ofBijective φ hφ
  have he := Fintype.sum_equiv e
    (fun x => if (φ x).cycleType = {n} then (1:ℚ) else 0)
    (fun σ => if σ.cycleType = {n} then (1:ℚ) else 0) (fun _ => rfl)
  have hn' : n ≠ 0 := by omega
  rw [he, sum_boole, card_of_cycleType_singleton hn hc.ge,
    Fintype.card_congr e, Fintype.card_perm, hc, Nat.choose_self, mul_one,
    div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (Nat.cast_ne_zero.mpr hn'),
    one_mul, mul_comm, ← Nat.cast_mul, Nat.mul_factorial_pred hn']

/-- The rational full-cycle indicator and its mean, expressed using only
coset actions of cyclic subgroups of the original abstract group. -/
theorem full_cycle (φ : G →* Perm β) (hφ : Function.Bijective φ)
    {n : ℕ} (hn : 2 ≤ n) (hc : Fintype.card β = n) :
    ∃ w : G → ℚ, (∀ x : G, (if (φ x).cycleType = {n} then (1:ℚ) else 0) =
      ∑ y : G, w y * (mark (zpowers y) x:ℚ)) ∧ (∑ y : G, w y) = 1 / (n:ℚ) := by
  obtain ⟨w,hw⟩ := expand _ (single_cycle_invariant φ n)
  exact ⟨w,hw,(average hw).trans (full_cycle_mean φ hφ hn hc)⟩

end TaylorGalois.Marks
