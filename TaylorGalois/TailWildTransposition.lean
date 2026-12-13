import TaylorGalois.InertiaWildCharacter
import Mathlib.GroupTheory.Perm.Support

/-!
# A wild transposition from a two-point inertia orbit

If every other orbit has odd size, the normal two-subgroup fixes every
other point. Its quotient has odd order, so it must move the two-point
orbit and therefore contains a transposition.
-/

noncomputable section
namespace TaylorGalois.Tail
open MulAction Subgroup Equiv
open scoped Classical

variable {G X : Type*} [Group G] [Finite G] [MulAction G X]
    [Fintype X] [DecidableEq X]

omit [Finite G] [Fintype X] [DecidableEq X] in
theorem exists_moved_of_prime_orbit {p : ℕ} (hp : p.Prime)
    (W : Subgroup G) (hc : p.Coprime W.index) (x : X)
    (hx : (orbit G x).ncard = p) : ∃ σ : W, σ • x ≠ x := by
  by_contra! h
  have hsub : W ≤ stabilizer G x := by
    intro σ hσ
    exact h ⟨σ,hσ⟩
  have hd := Subgroup.index_dvd_of_le hsub
  rw [index_stabilizer, hx] at hd
  exact (hp.coprime_iff_not_dvd.mp hc) hd

omit [Finite G] in
theorem wild_transposition (W : Subgroup G) [W.Normal]
    (hW : IsPGroup 2 W) (hc : Nat.Coprime 2 (Nat.card (G ⧸ W)))
    (x : X) (hx : (orbit G x).ncard = 2)
    (ho : ∀ y ∉ orbit G x, Odd (orbit G y).ncard) :
    ∃ σ : G, (toPermHom G X σ).IsSwap := by
  obtain ⟨σ,hσ⟩ := exists_moved_of_prime_orbit Nat.prime_two W
    (by simpa only [Subgroup.index_eq_card] using hc) x hx
  have hfix (y : X) (hy : y ∉ orbit G x) : (σ : G) • y = y :=
    normal_pGroup_fixes_of_orbit_coprime Nat.prime_two W hW y
      (Nat.coprime_two_left.mpr (ho y hy)) σ
  let τ := toPermHom G X (σ : G)
  have hne : τ ≠ 1 := by
    intro hh
    exact hσ (by change τ x = x; rw [hh]; rfl)
  have hsub : τ.support ⊆ (orbit G x).toFinset := by
    intro y hy
    rw [Set.mem_toFinset]
    by_contra hn
    exact (Perm.mem_support.mp hy) (hfix y hn)
  have hle : τ.support.card ≤ 2 := by
    have h := Finset.card_le_card hsub
    simpa only [← Set.ncard_eq_toFinset_card', hx] using h
  exact ⟨σ, Perm.card_support_eq_two.mp
    (le_antisymm hle (Perm.two_le_card_support_of_ne_one hne))⟩

end TaylorGalois.Tail
