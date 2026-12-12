import TaylorGalois.PermutationBase

/-!
# The two primes in degree seven

Intersect with the alternating group. A 7-cycle yields primitivity and a
5-cycle yields threefold transitivity. The pointwise stabilizer of any
triple has index 210. An involution exists, and being even it fixes three
letters, so the even subgroup has order at least 420. Its index in the
alternating group is at most six, forcing equality by simplicity.
-/

open Equiv Equiv.Perm MulAction Subgroup

namespace TaylorGalois

variable {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)}

private theorem seven_cycle {p : ℕ} (hp : p.Prime)
    (hn : Nat.card α = 7) (hbig : 7 < 2 * p) (hd : p ∣ Nat.card G) :
    ∃ σ ∈ G ⊓ alternatingGroup α, σ.IsCycle ∧ σ.support.card = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨⟨σ,hσ⟩,ho⟩ := exists_prime_orderOf_dvd_card' p hd
  rw [Subgroup.orderOf_mk] at ho
  have hc : σ.IsCycle := isCycle_of_prime_order' (ho.symm ▸ hp)
    (by rw [ho, ← Nat.card_eq_fintype_card, hn]; exact hbig)
  have he : σ.support.card = p := hc.orderOf.symm.trans ho
  refine ⟨σ,⟨hσ,?_⟩,hc,he⟩
  change σ ∈ alternatingGroup α
  rw [mem_alternatingGroup, hc.sign, he, (hp.odd_of_ne_two (by omega)).neg_one_pow, neg_neg]

private theorem seven_support (σ : Perm α) (hσ : σ ∈ G) :
    {x : α | (⟨σ,hσ⟩ : G) • x ≠ x}.ncard = σ.support.card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_support]
  rfl

private theorem seven_threefold (hn : Nat.card α = 7)
    {σ τ : Perm α} (hσ : σ ∈ G) (hc : σ.IsCycle) (hs : σ.support.card = 7)
    (hτ : τ ∈ G) (hd : τ.IsCycle) (ht : τ.support.card = 5) :
    IsMultiplyPretransitive G α 3 := by
  have hfull : σ.support = Finset.univ :=
    (Finset.card_eq_iff_eq_univ _).mp (by rw [← Nat.card_eq_fintype_card, hn, hs])
  have hm (a : α) : σ a ≠ a := mem_support.mp (by rw [hfull]; exact Finset.mem_univ _)
  have htr : IsPretransitive G α := by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨i,hi⟩ := hc.exists_zpow_eq (hm a) (hm b)
    exact ⟨⟨σ ^ i, G.zpow_mem hσ i⟩,hi⟩
  have hprim : IsPreprimitive G α := primitive_of_long_prime_cycle
    (g := (⟨σ,hσ⟩ : G)) hc
    (by rw [seven_support,hs]; decide)
    (by rw [seven_support,hs,hn]; decide)
  refine marggraff (f := 2) hprim (g := (⟨τ,hτ⟩ : G)) hd ?_
  have hsum := Set.ncard_add_ncard_compl {a : α | (⟨τ,hτ⟩ : G) • a = a}
  have hcard : {a : α | (⟨τ,hτ⟩ : G) • a = a}ᶜ.ncard = 5 :=
    (seven_support τ hτ).trans ht
  omega

private theorem seven_even_involution (hn : Nat.card α = 7)
    {σ : Perm α} (hσ : σ ∈ alternatingGroup α) (ho : orderOf σ = 2) :
    σ.support.card = 4 := by
  have h2 : σ ^ 2 = 1 := by rw [← ho,pow_orderOf_eq_one]
  have hmin := two_le_card_support_of_ne_one (f := σ)
    (fun he ↦ by rw [orderOf_eq_one_iff.mpr he] at ho; contradiction)
  have hmax := σ.support.card_le_univ
  rw [← Nat.card_eq_fintype_card, hn] at hmax
  have hd := two_dvd_card_support h2
  rw [mem_alternatingGroup, sign_of_pow_two_eq_one h2, card_fixedPoints, sum_cycleType,
    Nat.sub_sub_self σ.support.card_le_univ] at hσ
  by_contra hne
  have hodd : Odd (σ.support.card / 2) := by
    rcases (show σ.support.card = 2 ∨ σ.support.card = 6 by omega) with he|he
    · exact ⟨0,by omega⟩
    · exact ⟨1,by omega⟩
  rw [hodd.neg_one_pow] at hσ
  norm_num at hσ

private theorem seven_card (hn : Nat.card α = 7) (hG : G ≤ alternatingGroup α)
    (htr : IsMultiplyPretransitive G α 3) : 420 ≤ Nat.card G := by
  have hind (S : Set α) (hS : S.ncard = 3) : (fixingSubgroup G S).index = 210 := by
    have he := htr.index_of_fixingSubgroup_mul hS
    rw [hn] at he
    norm_num [Nat.factorial] at he
    omega
  obtain ⟨T,_,hT⟩ := Set.exists_subset_card_eq (s := (Set.univ : Set α))
    (n := 3) (by rw [Set.ncard_univ,hn]; decide)
  have h2 : 2 ∣ Nat.card G := by
    apply dvd_trans _ (fixingSubgroup G T).index_dvd_card
    rw [hind T hT]
    decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨⟨σ,hσ⟩,ho⟩ := exists_prime_orderOf_dvd_card' 2 h2
  rw [Subgroup.orderOf_mk] at ho
  have hs := seven_even_involution hn (hG hσ) ho
  let S := {a : α | σ a = a}
  have hS : S.ncard = 3 := by
    have he : Sᶜ = (σ.support : Set α) := by ext; simp [S]
    have hsum := Set.ncard_add_ncard_compl S
    rw [he,Set.ncard_coe_finset,hs,hn] at hsum
    omega
  have hfix : (⟨σ,hσ⟩ : G) ∈ fixingSubgroup G S :=
    (mem_fixingSubgroup_iff G).mpr fun _ h ↦ h
  have hd := orderOf_dvd_natCard (⟨⟨σ,hσ⟩,hfix⟩ : fixingSubgroup G S)
  rw [Subgroup.orderOf_mk,Subgroup.orderOf_mk,ho] at hd
  have hle := Nat.le_of_dvd Nat.card_pos hd
  rw [← (fixingSubgroup G S).index_mul_card, hind S hS]
  omega

/-- In degree seven, divisibility by 5 and 7 alone forces the alternating
group, without an additional transitivity hypothesis. -/
theorem alternating_of_seven (hn : Nat.card α = 7)
    (h5 : 5 ∣ Nat.card G) (h7 : 7 ∣ Nat.card G) : alternatingGroup α ≤ G := by
  have : Nontrivial α := by
    rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card,hn]
    decide
  let H := G ⊓ alternatingGroup α
  have hH : H ≤ alternatingGroup α := inf_le_right
  obtain ⟨σ,hσ,hc,hs⟩ := seven_cycle (by decide) hn (by decide) h7
  obtain ⟨τ,hτ,hd,ht⟩ := seven_cycle (by decide) hn (by decide) h5
  have hle := seven_card hn hH (seven_threefold hn hσ hc hs hτ hd ht)
  have hi : H.index ≤ 12 := by
    have he := H.index_mul_card
    rw [Nat.card_perm, hn] at he
    have h := Nat.mul_le_mul_left H.index hle
    rw [he] at h
    norm_num [Nat.factorial] at h
    omega
  have hrel : H.relIndex (alternatingGroup α) < Nat.card α := by
    have he := Subgroup.relIndex_mul_index hH
    rw [alternatingGroup.index_eq_two] at he
    omega
  have ha : alternatingGroup α ≤ H :=
    (alternating_restriction_iff (by omega) hH hrel).mpr le_rfl
  exact ha.trans inf_le_left

end TaylorGalois
