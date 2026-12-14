import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Extracting the shifted-exponential prime cycle

Cauchy's theorem gives an actual permutation cycle when all but one of
the invariant root fibers have fewer than `p` elements.  This is the
finite-action step needed after the two Newton root counts.  The
faithfulness hypothesis is essential: group order by itself does not
assert that an element moves a root.
-/

noncomputable section
namespace TaylorGalois.Mittag
open MulAction Subgroup Equiv Set
open scoped Classical Pointwise

variable {G X : Type*} [Group G] [Finite G] [MulAction G X]
    [Fintype X] [DecidableEq X]

omit [Finite G] [DecidableEq X] in
/-- An element of prime order fixes each point whose full group orbit
has size less than that prime. -/
theorem prime_order_fixes_small_orbit {p : ℕ} (hp : p.Prime)
    (σ : G) (hσ : orderOf σ=p) (x : X) (hx : (orbit G x).ncard < p) :
    σ • x=x := by
  let H := zpowers σ
  have hd : (orbit H x).ncard ∣ p := by
    have h := (stabilizer H x).index_dvd_card
    rw [index_stabilizer, show Nat.card H=orderOf σ from Nat.card_zpowers σ, hσ] at h
    exact h
  have hle : (orbit H x).ncard ≤ (orbit G x).ncard :=
    Set.ncard_le_ncard (orbit_subgroup_subset H x)
  have hone : (orbit H x).ncard=1 :=
    (hp.eq_one_or_self_of_dvd _ hd).resolve_right (by omega)
  let : Fintype (orbit H x) := Fintype.ofFinite _
  have hfix : x ∈ fixedPoints H X := by
    apply (mem_fixedPoints_iff_card_orbit_eq_one (M := H) (a := x)).mpr
    change Nat.card (orbit H x)=1 at hone
    simpa only [Nat.card_eq_fintype_card] using hone
  exact hfix ⟨σ,mem_zpowers σ⟩

/-- A prime divisor of a faithful finite action yields one prime cycle
when all possible other orbits are smaller and at most `p` points remain. -/
theorem prime_cycle_of_small_other_orbits [FaithfulSMul G X]
    {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card G)
    (S : Set X) (hS : S.ncard ≤ p)
    (hsmall : ∀ x ∉ S, (orbit G x).ncard < p) :
    ∃ σ : G, (toPermHom G X σ).IsCycle ∧
      (toPermHom G X σ).support.card=p ∧
      ∀ x ∉ S, σ • x=x := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨σ,hσ⟩ := exists_prime_orderOf_dvd_card' p hd
  let τ := toPermHom G X σ
  have horder : orderOf τ=p := by
    rw [show τ=toPermHom G X σ from rfl,
      orderOf_injective (toPermHom G X) MulAction.toPerm_injective, hσ]
  have hfix : ∀ x ∉ S, σ • x=x := fun x hx =>
    prime_order_fixes_small_orbit hp σ hσ x (hsmall x hx)
  have hsub : τ.support ⊆ S.toFinset := by
    intro x hx
    rw [Set.mem_toFinset]
    by_contra hn
    exact (Perm.mem_support.mp hx) (hfix x hn)
  have hle : τ.support.card ≤ p := by
    have hh := Finset.card_le_card hsub
    rw [← Set.ncard_eq_toFinset_card'] at hh
    exact hh.trans hS
  have hcycle : τ.IsCycle := Perm.isCycle_of_prime_order (horder ▸ hp) (by
    rw [horder]
    have := hp.pos
    omega)
  exact ⟨σ,hcycle,hcycle.orderOf.symm.trans horder,hfix⟩

/-- A fixed set bounds the orbit of each of its points. -/
theorem orbit_ncard_le_of_fixed {S : Set X} (hS : IsFixedBlock G S)
    {x : X} (hx : x ∈ S) : (orbit G x).ncard ≤ S.ncard := by
  apply Set.ncard_le_ncard _ (Set.toFinite S)
  rintro y ⟨σ,rfl⟩
  have hm := smul_mem_smul_set (a := σ) hx
  rw [hS] at hm
  exact hm

/-- The reduction argument may leave fewer than `2p` roots unfixed.
That is already enough: an element of prime order supported there can
have only one nontrivial cycle. -/
theorem prime_cycle_of_fixed_complement [FaithfulSMul G X]
    {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card G)
    (S : Set X) (hS : S.ncard < 2*p)
    (hfix : ∀ σ : G, ∀ x ∉ S, σ • x=x) :
    ∃ σ : G, (toPermHom G X σ).IsCycle ∧
      (toPermHom G X σ).support.card=p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨σ,hσ⟩ := exists_prime_orderOf_dvd_card' p hd
  let τ := toPermHom G X σ
  have horder : orderOf τ=p := by
    rw [show τ=toPermHom G X σ from rfl,
      orderOf_injective (toPermHom G X) MulAction.toPerm_injective, hσ]
  have hsub : τ.support ⊆ S.toFinset := by
    intro x hx
    rw [Set.mem_toFinset]
    by_contra hn
    exact (Perm.mem_support.mp hx) (hfix σ x hn)
  have hle : τ.support.card < 2*p := by
    have hh := Finset.card_le_card hsub
    rw [← Set.ncard_eq_toFinset_card'] at hh
    exact hh.trans_lt hS
  have hcycle : τ.IsCycle := Perm.isCycle_of_prime_order (horder ▸ hp)
    (by simpa only [horder] using hle)
  exact ⟨σ,hcycle,hcycle.orderOf.symm.trans horder⟩

end TaylorGalois.Mittag
