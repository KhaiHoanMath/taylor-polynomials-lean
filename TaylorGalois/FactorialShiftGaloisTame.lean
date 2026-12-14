import TaylorGalois.InertiaWildCharacter
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Tame inertia actions with small orbits

A normal p-group fixes every orbit smaller than p. Faithfulness then
annihilates that subgroup, so a cyclic quotient gives a cyclic action.
A generator of a cyclic action is one cycle when just one orbit is
nontrivial.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Mittag
open MulAction Subgroup Equiv Set
open scoped Classical Pointwise

theorem normal_pGroup_eq_bot_of_small_orbits
    {G X : Type*} [Group G] [MulAction G X] [Finite X] [FaithfulSMul G X]
    {p : ℕ} (hp : p.Prime) (W : Subgroup G) [W.Normal]
    (hW : IsPGroup p W) (hsmall : ∀ x : X, (orbit G x).ncard < p) : W = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall W).mpr
  intro g hg
  apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
  intro x
  have hpos : 0 < (orbit G x).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,mem_orbit_self x⟩
  have hc : p.Coprime (orbit G x).ncard := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hpos (hsmall x))
  have hh := normal_pGroup_fixes_of_orbit_coprime hp W hW x hc ⟨g,hg⟩
  simpa only [Subgroup.mk_smul,one_smul] using hh

theorem isCyclic_of_small_orbits_and_cyclic_tame_quotient
    {G X : Type*} [Group G] [MulAction G X] [Finite X] [FaithfulSMul G X]
    {p : ℕ} (hp : p.Prime) (W : Subgroup G) [W.Normal]
    (hW : IsPGroup p W) [IsCyclic (G ⧸ W)]
    (hsmall : ∀ x : X, (orbit G x).ncard < p) : IsCyclic G := by
  have hbot := normal_pGroup_eq_bot_of_small_orbits hp W hW hsmall
  apply isCyclic_of_injective (QuotientGroup.mk' W)
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  have hm : g ∈ W := (QuotientGroup.eq_one_iff g).mp hg
  rw [hbot] at hm
  exact Subgroup.mem_bot.mp hm

end TaylorGalois.Mittag
