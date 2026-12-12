import TaylorGalois.PermutationJordan

/-!
# Frobenius witnesses in degrees six and ten

In degree six an element of order five ensures primitivity. A nonidentity
cube fixing at least four letters is a transposition. In degree ten the
square of a permutation of order dividing fourteen is either trivial or
has order seven, giving Jordan's prime-cycle criterion in the second case.
-/

open Equiv Equiv.Perm MulAction

namespace TaylorGalois

variable {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)}
    [IsPretransitive G α]

/-- The six-letter criterion in its stronger symmetric-group form. -/
theorem six_symmetric_of_frobenius (hn : Nat.card α = 6) (h5 : 5 ∣ Nat.card G)
    {σ : Perm α} (hσ : σ ∈ G) (hfix : 4 ≤ {x : α | (σ ^ 3) x = x}.ncard)
    (hne : σ ^ 3 ≠ 1) : G = ⊤ := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨⟨τ,hτ⟩,ho⟩ := exists_prime_orderOf_dvd_card' 5 h5
  rw [Subgroup.orderOf_mk] at ho
  have hc : τ.IsCycle := isCycle_of_prime_order'
    (by rw [ho]; decide) (by rw [ho, ← Nat.card_eq_fintype_card, hn]; decide)
  have hprim := primitive_of_one_fixed_cycle hτ hc (by rw [← hc.orderOf,ho,hn])
  let F := {x : α | (σ ^ 3) x = x}
  have he : Fᶜ = ((σ ^ 3).support : Set α) := by ext; simp [F]
  have hsum := Set.ncard_add_ncard_compl F
  rw [he, Set.ncard_coe_finset, hn] at hsum
  change 4 ≤ F.ncard at hfix
  have hmin := two_le_card_support_of_ne_one hne
  have hswap : (σ ^ 3).IsSwap := card_support_eq_two.mp (by omega)
  exact subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hprim _ hswap (G.pow_mem hσ 3)

/-- In degree six the order-five and fixed-point witnesses suffice. -/
theorem six_of_frobenius (hn : Nat.card α = 6) (h5 : 5 ∣ Nat.card G)
    {σ : Perm α} (hσ : σ ∈ G) (hfix : 4 ≤ {x : α | (σ ^ 3) x = x}.ncard)
    (hne : σ ^ 3 ≠ 1) : alternatingGroup α ≤ G := by
  rw [six_symmetric_of_frobenius hn h5 hσ hfix hne]
  exact le_top

/-- A Frobenius element of order seven or fourteen in degree ten. -/
theorem ten_of_frobenius (hn : Nat.card α = 10)
    {σ : Perm α} (hσ : σ ∈ G) (hpow : σ ^ 14 = 1)
    (hne : σ ^ 2 ≠ 1) : alternatingGroup α ≤ G := by
  have hp : Nat.Prime 7 := by decide
  have hd : orderOf (σ ^ 2) ∣ 7 := by
    rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul]
    exact hpow
  have he : orderOf (σ ^ 2) = 7 :=
    (hp.eq_one_or_self_of_dvd _ hd).resolve_left (mt orderOf_eq_one_iff.mp hne)
  have h := orderOf_dvd_natCard (⟨σ ^ 2, G.pow_mem hσ 2⟩ : G)
  rw [Subgroup.orderOf_mk,he] at h
  exact alternating_of_large_prime_dvd hp (by omega) (by omega) h

end TaylorGalois
