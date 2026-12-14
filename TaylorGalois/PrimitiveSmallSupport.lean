import TaylorGalois.PrimitiveOrbitalLong
import TaylorGalois.PrimitiveOrbitalShort
import TaylorGalois.PermutationIsolatedCycle

/-!
# A quantitative support theorem for primitive permutation groups

The uniprimitive case follows from orbital graphs and their distinguishers;
the doubly transitive case uses the proved commutator average. This
supplies the group-theoretic small-support input with no classification
theorem or additional group hypothesis.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois
open Equiv Equiv.Perm MulAction Finset
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)}

theorem alternating_of_primitive_small_support (hG : IsPreprimitive G α)
    (hn : 40 ≤ Nat.card α) {σ : Perm α} (hσ : σ ∈ G) (hne : σ ≠ 1)
    (hsmall : 4 * σ.support.card ^ 2 < Nat.card α) : alternatingGroup α ≤ G := by
  letI := hG
  by_cases htwo : IsMultiplyPretransitive G α 2
  · apply alternating_of_small_support htwo hn hσ hne
    have hm := two_le_card_support_of_ne_one hne
    nlinarith
  obtain ⟨x,hx⟩ := not_forall.mp (fun h => hne (Perm.ext h))
  have hxy : x ≠ σ x := Ne.symm hx
  let D := (PrimitiveOrbital.distinguishers G x (σ x)).card
  have hDm : D ≤ σ.support.card := card_le_card
    (PrimitiveOrbital.distinguishers_subset_support (⟨σ,hσ⟩ : G) x)
  have hbound : Nat.card α ≤ 4*D^2 := by
    by_cases hlong : ∃ u v : α, 2 < (PrimitiveOrbital.orbitalGraph G x (σ x)).dist u v
    · have hh := PrimitiveOrbital.orbital_long_distinguishers_square hxy hlong
      rw [Nat.card_eq_fintype_card] at hn ⊢
      change 2*(Fintype.card α-1) ≤ 3*D^2 at hh
      have hs : Fintype.card α-1+1 = Fintype.card α := Nat.sub_add_cancel (by omega)
      nlinarith
    · exact PrimitiveOrbital.orbital_short_distinguishers_square htwo hxy
        (by push_neg at hlong; exact hlong)
  have hsquare := Nat.pow_le_pow_left hDm 2
  omega

/-- Every nonidentity element of a primitive group not containing the
alternating group moves at least half the square root of the degree. -/
theorem primitive_support_square_bound (hG : IsPreprimitive G α)
    (hn : 40 ≤ Nat.card α) (hnot : ¬ alternatingGroup α ≤ G)
    {σ : Perm α} (hσ : σ ∈ G) (hne : σ ≠ 1) :
    Nat.card α ≤ 4 * σ.support.card ^ 2 := by
  by_contra! hsmall
  exact hnot (alternating_of_primitive_small_support hG hn hσ hne hsmall)

namespace PermutationMerging

/-- The isolated-prime construction now applies to every primitive
group, with an explicit square-root support cutoff. -/
theorem alternating_of_primitive_merging_isolated_prime
    (hG : IsPreprimitive G α) (hn : 40 ≤ Nat.card α)
    {σ : Perm α} (hσ : σ ∈ G) {M p d : ℕ} {source : Multiset ℕ}
    (hm : IsMerging M source σ.partition.parts) (hp : p.Prime) (hMp : M < p)
    (hd : source.count d = 1) (hpd : p ∣ d)
    (honly : ∀ e ∈ source, p ∣ e → e = d) (hsmall : 4*d^2 < Nat.card α) :
    alternatingGroup α ≤ G := by
  obtain ⟨τ,hτ,hne,hcard⟩ := exists_small_support_of_merging hσ hm hp hMp hd hpd honly
  exact alternating_of_primitive_small_support hG hn hτ hne (by rwa [hcard])

end PermutationMerging
end TaylorGalois
