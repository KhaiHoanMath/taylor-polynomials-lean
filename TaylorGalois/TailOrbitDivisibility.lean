import TaylorGalois.TailLargerOrbits

/-!
# A block alternative without an inertia-fixed root

A block larger than the complement of a subgroup orbit meets every
translate of that orbit. The subgroup is consequently transitive on
the block system, so the number of blocks divides the orbit length.
-/

noncomputable section
namespace TaylorGalois.Tail
open MulAction Subgroup Set
open scoped Pointwise

variable {G α : Type*} [Group G] [MulAction G α]

/-- Either a block fits into the complement of a subgroup orbit, or
the number of ambient blocks divides the subgroup-orbit length.
No fixed point of the subgroup is assumed. -/
theorem block_small_or_numBlocks_dvd_orbit [Finite α]
    {B : Set α} (hB : IsBlock G B) (I : Subgroup G) {x : α} (hx : x ∈ B) :
    B.ncard ≤ (orbit I x)ᶜ.ncard ∨ (orbit G B).ncard ∣ (orbit I x).ncard := by
  by_cases hsmall : B.ncard ≤ (orbit I x)ᶜ.ncard
  · exact Or.inl hsmall
  right
  have hsub : orbit G B ⊆ orbit I B := by
    rintro T ⟨g, rfl⟩
    have hmeet : (g • B ∩ orbit I x).Nonempty := by
      by_contra h
      have ht : g • B ⊆ (orbit I x)ᶜ := by
        intro y hy hO
        exact h ⟨y, hy, hO⟩
      have hc := Set.ncard_le_ncard ht
      rw [Set.ncard_smul_set] at hc
      exact hsmall hc
    obtain ⟨y, hyB, i, hi⟩ := hmeet
    have he : g • B = (i : G) • B :=
      hB.smul_eq_smul_of_nonempty ⟨y, hyB, hi ▸ smul_mem_smul_set hx⟩
    exact ⟨i, he.symm⟩
  have he : orbit I B = orbit G B := by
    apply Set.Subset.antisymm ?_ hsub
    rintro T ⟨i, rfl⟩
    exact ⟨(i : G), rfl⟩
  rw [← he, ← index_stabilizer, ← index_stabilizer]
  exact Subgroup.index_dvd_of_le ((hB.subgroup : IsBlock I B).stabilizer_le hx)

/-- The block-number alternative for orbits of a normal subgroup. -/
theorem normal_orbit_small_or_numBlocks_dvd [Finite α]
    (H I : Subgroup G) [H.Normal] (x : α) :
    (orbit H x).ncard ≤ (orbit I x)ᶜ.ncard ∨
      (orbit G (orbit H x)).ncard ∣ (orbit I x).ncard :=
  block_small_or_numBlocks_dvd_orbit (IsBlock.orbit_of_normal x) I (mem_orbit_self x)

end TaylorGalois.Tail
