import TaylorGalois.Permutation
import Mathlib.GroupTheory.Sylow
import Mathlib.Data.Nat.Prime.Factorial

/-!
# The prime-cycle theorem and its use in recognition

For a p-cycle, Marggraff gives all permutations of its fixed points F.
In the pointwise stabilizer of F a subgroup of order p is Sylow, since
that stabilizer embeds in the permutations on the p remaining letters.
We can therefore lift two swaps on F to elements normalizing the p-cycle's
cyclic subgroup. Their commutator acts as a three-cycle on F and centralizes
the p-cycle, so a power correction isolates the three-cycle.
-/

open Equiv Equiv.Perm MulAction Subgroup
open scoped Pointwise

namespace TaylorGalois

private theorem conjugate_power_of_order_prime {H : Type*} [Group H] [Finite H]
    {p : ℕ} (hp : Nat.Prime p) (hd : Nat.card H ∣ p.factorial)
    {σ τ : H} (hσ : orderOf σ = p) (hτ : orderOf τ = p) :
    ∃ (h : H) (i : ℤ), h * τ * h⁻¹ = σ ^ i := by
  have : Fact p.Prime := ⟨hp⟩
  have aux (z : H) (hz : orderOf z = p) :
      ∃ P : Sylow p H, (P : Subgroup H) = zpowers z := by
    have hc : Nat.card (zpowers z) = p := (Nat.card_zpowers z).trans hz
    have hpg : IsPGroup p (zpowers z) := IsPGroup.of_card (hc.trans (pow_one p).symm)
    refine ⟨hpg.toSylow ?_,rfl⟩
    intro hi
    have hd' := hd
    rw [← (zpowers z).card_mul_index, hc, ← Nat.mul_factorial_pred hp.ne_zero,
      mul_dvd_mul_iff_left hp.ne_zero] at hd'
    exact (Nat.not_le.mpr (Nat.pred_lt hp.ne_zero)) (hp.dvd_factorial.mp (hi.trans hd'))
  obtain ⟨P,hP⟩ := aux σ hσ
  obtain ⟨Q,hQ⟩ := aux τ hτ
  obtain ⟨h,hh⟩ := exists_smul_eq H Q P
  have hm : MulAut.conj h τ ∈ zpowers σ := by
    rw [← hP, ← hh]
    change MulAut.conj h τ ∈ ((h • Q : Sylow p H) : Set H)
    rw [Sylow.coe_smul]
    have hτQ : τ ∈ (Q : Set H) := by
      change τ ∈ (Q : Subgroup H)
      rw [hQ]
      exact mem_zpowers τ
    exact Set.smul_mem_smul_set hτQ
  obtain ⟨i,hi⟩ := mem_zpowers_iff.mp hm
  exact ⟨h,i,hi.symm⟩

variable {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)}

omit [DecidableEq α] in
private theorem card_fixing (s : Set α) :
    Nat.card (fixingSubgroup (Perm α) s) = (Nat.card α - s.ncard).factorial := by
  have h := (Equiv.Perm.isMultiplyPretransitive α s.ncard).index_of_fixingSubgroup_mul
    (s := s) rfl
  apply Nat.mul_left_cancel (show 0 < (fixingSubgroup (Perm α) s).index from
    Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
  rw [Subgroup.index_mul_card, Nat.card_perm, h]

private theorem normalizing_lift {σ : Perm α} (hσ : σ ∈ G)
    (hc : σ.IsCycle) (hp : Nat.Prime σ.support.card)
    (ht : IsMultiplyPretransitive G α {x : α | σ x = x}.ncard)
    {ρ : Perm α} (hr : Set.BijOn ρ {x : α | σ x = x} {x : α | σ x = x}) :
    ∃ (u : Perm α) (i : ℤ), u ∈ G ∧ (∀ x, σ x = x → u x = ρ x) ∧
      u * σ * u⁻¹ = σ ^ i := by
  classical
  let F := {x : α | σ x = x}
  let e := Fintype.equivFinOfCardEq (show Fintype.card F = F.ncard from by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
  let i : Fin F.ncard ↪ α := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  obtain ⟨v,hv⟩ := isMultiplyPretransitive_iff.mp ht i (i.trans ρ.toEmbedding)
  have hv' (x : α) (hx : x ∈ F) : (v : Perm α) x = ρ x := by
    have hj : i (e ⟨x,hx⟩) = x := by simp [i]
    have he := DFunLike.congr_fun hv (e ⟨x,hx⟩)
    change (v : Perm α) (i _) = ρ (i _) at he
    rwa [hj] at he
  have hvF : Set.BijOn (v : Perm α) F F := hr.congr fun x hx ↦ (hv' x hx).symm
  let H := G ⊓ fixingSubgroup (Perm α) F
  have he : Fᶜ = (σ.support : Set α) := by ext; simp [F]
  have hd : Nat.card H ∣ σ.support.card.factorial := by
    have hd' : Nat.card H ∣ Nat.card (fixingSubgroup (Perm α) F) :=
      Subgroup.card_dvd_of_le inf_le_right
    have hsum := Set.ncard_add_ncard_compl F
    rw [he, Set.ncard_coe_finset] at hsum
    rwa [card_fixing, show Nat.card α - F.ncard = σ.support.card from by omega] at hd'
  have h₁ : σ ∈ H := ⟨hσ, (mem_fixingSubgroup_iff _).mpr (fun _ h ↦ h)⟩
  have h₂ : v.val * σ * v.val⁻¹ ∈ H := by
    refine ⟨G.mul_mem (G.mul_mem v.prop hσ) (G.inv_mem v.prop),
      (mem_fixingSubgroup_iff _).mpr ?_⟩
    intro x hx
    have hf : σ (v.val⁻¹ x) = v.val⁻¹ x := hvF.perm_inv.1 hx
    change v.val (σ (v.val⁻¹ x)) = x
    rw [hf]
    exact v.val.apply_symm_apply x
  have ho : orderOf (⟨v.val * σ * v.val⁻¹,h₂⟩ : H) = σ.support.card := by
    rw [Subgroup.orderOf_mk]
    exact ((MulAut.conj v.val).orderOf_eq σ).trans hc.orderOf
  obtain ⟨h,j,hj⟩ := conjugate_power_of_order_prime hp hd
    (σ := (⟨σ,h₁⟩ : H)) (by rw [Subgroup.orderOf_mk, hc.orderOf]) ho
  refine ⟨h.val * v.val, j, G.mul_mem h.prop.1 v.prop, ?_, ?_⟩
  · intro x hx
    rw [Perm.mul_apply, hv' x hx]
    exact (mem_fixingSubgroup_iff _).mp h.prop.2 _ (hr.1 hx)
  · have hconj : h.val * (v.val * σ * v.val⁻¹) * h.val⁻¹ = σ ^ j :=
      congrArg Subtype.val hj
    rw [← hconj]
    group

private theorem extract_from_centralizer {σ w ρ : Perm α}
    (hσ : σ ∈ G) (hc : σ.IsCycle) (hw : w ∈ G) (hcomm : Commute w σ)
    (hF : ∀ x, σ x = x → w x = ρ x)
    (hS : ∀ x, σ x ≠ x → ρ x = x) : ρ ∈ G := by
  obtain ⟨a,ha'⟩ := hc.nonempty_support
  have ha := mem_support.mp ha'
  have haw : σ (w a) ≠ w a := by
    have he : w (σ a) = σ (w a) := DFunLike.congr_fun hcomm.eq a
    rw [← he]
    exact w.injective.ne ha
  obtain ⟨j,hj⟩ := hc.exists_zpow_eq ha haw
  have heq : w = (σ ^ j) * ρ := by
    ext x
    rw [Perm.mul_apply]
    by_cases hx : σ x = x
    · rw [← hF x hx]
      have hy : σ (w x) = w x := by
        have he : w (σ x) = σ (w x) := DFunLike.congr_fun hcomm.eq x
        rw [← he,hx]
      exact (Function.IsFixedPt.perm_zpow hy j).symm
    · rw [hS x hx]
      obtain ⟨i,rfl⟩ := hc.exists_zpow_eq ha hx
      calc
        _ = (σ ^ i) (w a) := DFunLike.congr_fun (hcomm.zpow_right i).eq a
        _ = _ := by rw [← hj, ← Perm.mul_apply, ← Perm.mul_apply, ← zpow_add, ← zpow_add, add_comm i]
  rw [heq] at hw
  exact (G.mul_mem_cancel_left (G.zpow_mem hσ j)).mp hw

private theorem normalizers_commute_mod_centralizer {H : Type*} [Group H] {σ u v : H}
    {i j : ℤ} (hu : u * σ * u⁻¹ = σ ^ i) (hv : v * σ * v⁻¹ = σ ^ j) :
    Commute ((u * v)⁻¹ * (v * u)) σ := by
  have he : (u * v) * σ * (u * v)⁻¹ = (v * u) * σ * (v * u)⁻¹ := by
    calc
      _ = u * (v * σ * v⁻¹) * u⁻¹ := by group
      _ = σ ^ (i * j) := by rw [hv, ← conj_zpow, hu, zpow_mul]
      _ = v * (u * σ * u⁻¹) * v⁻¹ := by rw [hu, ← conj_zpow, hv, mul_comm i, zpow_mul]
      _ = _ := by group
  show (u * v)⁻¹ * (v * u) * σ = σ * ((u * v)⁻¹ * (v * u))
  calc
    _ = (u * v)⁻¹ * ((v * u) * σ * (v * u)⁻¹) * (v * u) := by group
    _ = _ := by rw [← he]; group

/-- Jordan's prime-cycle theorem. This proof does not invoke the classification
of finite simple groups. It applies even when the cycle is longer than half
the degree. -/
theorem alternating_of_prime_cycle (hG : IsPreprimitive G α)
    {σ : Perm α} (hσ : σ ∈ G) (hc : σ.IsCycle) (hp : Nat.Prime σ.support.card)
    (hfix : σ.support.card + 3 ≤ Nat.card α) : alternatingGroup α ≤ G := by
  let F : Set α := {x | σ x = x}
  have hsum : F.ncard + σ.support.card = Nat.card α := by
    have he : Fᶜ = (σ.support : Set α) := by ext; simp [F]
    rw [← Set.ncard_coe_finset, ← he, Set.ncard_add_ncard_compl]
  have hm : IsMultiplyPretransitive G α (F.ncard + 1) :=
    marggraff hG (g := ⟨σ,hσ⟩) hc rfl
  have ht : IsMultiplyPretransitive G α F.ncard :=
    isMultiplyPretransitive_of_le (n := F.ncard + 1) (by omega) (by have := hp.pos; omega)
  obtain ⟨a,ha,b,hb,c,hc',hab,hac,hbc⟩ := (Set.two_lt_ncard).mp
    (show 2 < F.ncard from by omega)
  have hA : Set.BijOn (swap a b) F F := Equiv.bijOn_swap ha hb
  have hB : Set.BijOn (swap a c) F F := Equiv.bijOn_swap ha hc'
  obtain ⟨u,i,hu,huF,huσ⟩ := normalizing_lift hσ hc hp ht hA
  obtain ⟨v,j,hv,hvF,hvσ⟩ := normalizing_lift hσ hc hp ht hB
  have h₃ := isThreeCycle_swap_mul_swap_same hab hac hbc
  apply alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hG h₃
  have hw := G.mul_mem (G.inv_mem (G.mul_mem hu hv)) (G.mul_mem hv hu)
  apply extract_from_centralizer hσ hc hw (normalizers_commute_mod_centralizer huσ hvσ)
  · intro x hx
    have hAB : swap a b * swap a c * (swap a b * swap a c) = swap a c * swap a b := by
      have he : (swap a b * swap a c) ^ 3 = 1 := by
        rw [← h₃.orderOf, pow_orderOf_eq_one]
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two, mul_eq_one_iff_eq_inv,
        mul_inv_rev, swap_inv, swap_inv] at he
      exact he
    have hy : (swap a b * swap a c) x ∈ F := hA.1 (hB.1 hx)
    rw [Perm.mul_apply]
    apply (u * v).injective
    rw [show (u * v) ((u * v)⁻¹ ((v * u) x)) = (v * u) x from (u * v).apply_symm_apply _]
    change v (u x) = u (v ((swap a b * swap a c) x))
    rw [huF x hx, hvF _ (hA.1 hx), hvF _ hy, huF _ (hB.1 hy)]
    exact DFunLike.congr_fun hAB.symm x
  · intro x hx
    have hxa : x ≠ a := fun he ↦ hx (he.symm ▸ ha)
    have hxb : x ≠ b := fun he ↦ hx (he.symm ▸ hb)
    have hxc : x ≠ c := fun he ↦ hx (he.symm ▸ hc')
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hxa hxc, swap_apply_of_ne_of_ne hxa hxb]

/-- The group step of the Newton-polygon criterion. The local input is exactly
that the indicated prime divides the order of the transitive group. -/
theorem alternating_of_large_prime_dvd [IsPretransitive G α]
    {p : ℕ} (hp : Nat.Prime p) (hl : Nat.card α < 2 * p)
    (hfix : p + 3 ≤ Nat.card α) (hd : p ∣ Nat.card G) : alternatingGroup α ≤ G := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨⟨σ,hσ⟩,ho⟩ := exists_prime_orderOf_dvd_card' p hd
  rw [Subgroup.orderOf_mk] at ho
  have hc : σ.IsCycle := isCycle_of_prime_order' (ho.symm ▸ hp)
    (by rw [ho, ← Nat.card_eq_fintype_card]; exact hl)
  have he : σ.support.card = p := hc.orderOf.symm.trans ho
  have hs : {x : α | (⟨σ,hσ⟩ : G) • x ≠ x}.ncard = p := by
    rw [← he, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_support]
    rfl
  have hG := primitive_of_long_prime_cycle (g := (⟨σ,hσ⟩ : G)) (α := α)
    hc (hs.symm ▸ hp) (by rw [hs]; exact hl)
  exact alternating_of_prime_cycle hG hσ hc (he.symm ▸ hp) (by rw [he]; exact hfix)

/-- The permutation implication in the modular recognition criterion. The
remaining cycle lengths in the witness permutation are unrestricted. -/
theorem alternating_of_long_prime_part [IsPretransitive G α]
    {p : ℕ} (hp : Nat.Prime p) (hl : Nat.card α < 2 * p)
    (hfix : p + 3 ≤ Nat.card α) {σ : Perm α} (hσ : σ ∈ G)
    (hpart : p ∈ σ.cycleType) : alternatingGroup α ≤ G := by
  apply alternating_of_large_prime_dvd hp hl hfix
  have h := orderOf_dvd_natCard (⟨σ,hσ⟩ : G)
  rw [Subgroup.orderOf_mk] at h
  exact (dvd_of_mem_cycleType hpart).trans h

/-- Exact recognition on the permutation side, for any one prescribed prime
in the interval. Turning witnesses into reductions additionally needs
Chebotarev, while the reverse direction uses Frobenius factorization. -/
theorem alternating_iff_transitive_prime_part
    {p : ℕ} (hp : Nat.Prime p) (hl : Nat.card α < 2 * p)
    (hfix : p + 3 ≤ Nat.card α) :
    alternatingGroup α ≤ G ↔ IsPretransitive G α ∧ ∃ σ ∈ G, p ∈ σ.cycleType := by
  constructor
  · intro ha
    have : Nontrivial α := by
      rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card]
      omega
    have htr := alternatingGroup.isPretransitive_of_three_le_card α (by omega)
    refine ⟨⟨fun x y ↦ ?_⟩,?_⟩
    · obtain ⟨u,hu⟩ := htr.exists_smul_eq x y
      exact ⟨⟨u.val, ha u.prop⟩, hu⟩
    have hd : p ∣ Nat.card (Perm α) := by
      rw [Nat.card_perm]
      exact Nat.dvd_factorial hp.pos (by omega)
    rw [← two_mul_nat_card_alternatingGroup] at hd
    have hn : ¬ p ∣ 2 := fun h ↦ by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨⟨σ,hσ⟩,ho⟩ := exists_prime_orderOf_dvd_card' p ((hp.dvd_mul.mp hd).resolve_left hn)
    rw [Subgroup.orderOf_mk] at ho
    have hc : σ.IsCycle := isCycle_of_prime_order' (ho.symm ▸ hp)
      (by rw [ho, ← Nat.card_eq_fintype_card]; exact hl)
    exact ⟨σ,ha hσ,by rw [hc.cycleType, ← hc.orderOf, ho]; simp⟩
  · rintro ⟨htr,σ,hσ,hpart⟩
    exact alternating_of_long_prime_part hp hl hfix hσ hpart

end TaylorGalois
