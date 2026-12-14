import TaylorGalois.PermutationJordan

/-!
# Prime and long cycles for shifted factorial sections

A prime cycle longer than one third of the degree restricts every
nontrivial proper block system to two blocks.  A single cycle longer
than half the degree and with a fixed point excludes that possibility.
Jordan's theorem then gives alternating containment, and an even length
for the long cycle gives the full symmetric group.
-/

noncomputable section
namespace TaylorGalois.Mittag
open Equiv Equiv.Perm MulAction Set
open scoped Pointwise Classical

variable {α : Type*} [Fintype α] [DecidableEq α]
    {G : Subgroup (Perm α)} [IsPretransitive G α]
    {σ τ : Perm α}

omit [IsPretransitive G α] in
private theorem moved_card (σ : Perm α) (hσ : σ ∈ G) :
    {x : α | (⟨σ,hσ⟩ : G) • x ≠ x}.ncard = σ.support.card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_support]
  rfl

/-- A prime cycle longer than one third of the degree and a proper
single cycle longer than half the degree force primitivity. -/
theorem primitive_of_prime_and_long_cycle
    (hσ : σ ∈ G) (hcσ : σ.IsCycle) (hp : σ.support.card.Prime)
    (hq : Nat.card α < 3*σ.support.card)
    (hτ : τ ∈ G) (hcτ : τ.IsCycle)
    (hl : Nat.card α < 2*τ.support.card)
    (hu : τ.support.card < Nat.card α) :
    IsPreprimitive G α where
  isTrivialBlock_of_isBlock := by
    intro B hB
    by_cases hsmall : B.Subsingleton
    · exact Or.inl hsmall
    right
    by_contra hproper
    have hm : 2 ≤ B.ncard := by
      rw [← B.ncard_le_one_iff_subsingleton] at hsmall
      omega
    have hne : B.Nonempty := (Set.ncard_pos B.toFinite).mp (by omega)
    have hhalf : 2*B.ncard ≤ Nat.card α := by
      have hh := le_of_not_gt (fun h => hproper (hB.eq_univ_of_card_lt h))
      omega
    have hqm : σ.support.card ≤ B.ncard := by
      by_contra! hlt
      have hd := block_dvd_cycle (g := (⟨σ,hσ⟩ : G)) hcσ hB hne
        (by simpa only [moved_card σ hσ] using hlt)
      rw [moved_card σ hσ] at hd
      rcases hp.eq_one_or_self_of_dvd _ hd with h | h <;> omega
    have hprod := hB.ncard_block_mul_ncard_orbit_eq hne
    have hr : (orbit G B).ncard = 2 := by
      have hlo : 2 ≤ (orbit G B).ncard := by
        by_contra! h
        have hh := Nat.mul_le_mul_left B.ncard (show (orbit G B).ncard ≤ 1 by omega)
        nlinarith
      have hhi : (orbit G B).ncard < 3 := by
        by_contra! h
        have hh := Nat.mul_le_mul_left B.ncard h
        nlinarith
      omega
    rw [hr] at hprod
    have hmd : B.ncard < τ.support.card := by omega
    have hd := block_dvd_cycle (g := (⟨τ,hτ⟩ : G)) hcτ hB hne
      (by simpa only [moved_card τ hτ] using hmd)
    rw [moved_card τ hτ] at hd
    obtain ⟨k,hk⟩ := hd
    have hk2 : 2 ≤ k := by
      by_contra! h
      have hh := Nat.mul_le_mul_left B.ncard (show k ≤ 1 by omega)
      omega
    have hh := Nat.mul_le_mul_left B.ncard hk2
    omega

/-- The prime-cycle form of Jordan's theorem after the two-cycle
primitivity argument. -/
theorem alternating_of_prime_and_long_cycle
    (hσ : σ ∈ G) (hcσ : σ.IsCycle) (hp : σ.support.card.Prime)
    (hq : Nat.card α < 3*σ.support.card)
    (hfix : σ.support.card+3 ≤ Nat.card α)
    (hτ : τ ∈ G) (hcτ : τ.IsCycle)
    (hl : Nat.card α < 2*τ.support.card)
    (hu : τ.support.card < Nat.card α) :
    alternatingGroup α ≤ G :=
  alternating_of_prime_cycle
    (primitive_of_prime_and_long_cycle hσ hcσ hp hq hτ hcτ hl hu)
    hσ hcσ hp hfix

/-- An even length for the long cycle makes it odd, so alternating
containment upgrades to full symmetry. -/
theorem symmetric_of_prime_and_long_even_cycle
    (hσ : σ ∈ G) (hcσ : σ.IsCycle) (hp : σ.support.card.Prime)
    (hq : Nat.card α < 3*σ.support.card)
    (hfix : σ.support.card+3 ≤ Nat.card α)
    (hτ : τ ∈ G) (hcτ : τ.IsCycle)
    (hl : Nat.card α < 2*τ.support.card)
    (hu : τ.support.card < Nat.card α) (he : Even τ.support.card) :
    G = ⊤ := by
  apply symmetric_of_alternating_of_odd
    (alternating_of_prime_and_long_cycle hσ hcσ hp hq hfix hτ hcτ hl hu) hτ
  rw [hcτ.sign, he.neg_one_pow]

end TaylorGalois.Mittag
