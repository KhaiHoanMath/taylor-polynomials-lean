import TaylorGalois.PermutationBlocks
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.GroupTheory.GroupAction.Jordan

/-!
# Marggraff's multiple transitivity theorem

A short proof by double counting. Let a cycle move k points and fix f ≥ 2.
Jordan's first theorem gives double transitivity. Suppose a point stabilizer
had a nontrivial system of blocks of size m on the other points. Transport
that system to each choice of base point a.

For a moved point x and any fixed point a, the block through x is either
cyclically fixed or has orbit length k/m. In the latter case m divides both
k and k+f−1, so f > m. In the former case m ≥ k and 2m ≤ k+f−1, so again
f > m. A single nonidentity power of the cycle (exponent max 1 (k/m))
therefore sends x to a common neighbor y in the block through x for every
fixed base point a. By double transitivity every y ≠ x must be such a
neighbor for at least f choices of a, whereas every a ≠ x has at most m
neighbors of x. This is impossible. Induct on f in the primitive stabilizer.
-/

open MulAction SubMulAction Subgroup Set
open scoped Pointwise

namespace TaylorGalois

variable {G α : Type*} [Group G] [MulAction G α] [Finite α]

private theorem fixed_count_gt {g : G} (h : (toPerm (β := α) g).IsCycle)
    {B : Set α} (hB : IsBlock (zpowers g) B) {x : α} (hx : x ∈ B) (hx' : g • x ≠ x)
    (hm : B.ncard ∣ Nat.card α - 1) (hm' : 2 * B.ncard ≤ Nat.card α - 1)
    (hf : 2 ≤ {y : α | g • y = y}.ncard) :
    B.ncard < {y : α | g • y = y}.ncard := by
  have hsum : {y : α | g • y ≠ y}.ncard + {y : α | g • y = y}.ncard = Nat.card α := by
    rw [add_comm]
    exact Set.ncard_add_ncard_compl {y : α | g • y = y}
  rcases cycle_block_or h hB hx hx' with he | ⟨hs,_⟩
  · have hd : B.ncard ∣ {y : α | g • y ≠ y}.ncard := ⟨_, he.symm⟩
    have hle := Nat.le_of_dvd (show 0 < (Nat.card α - 1) -
      {y : α | g • y ≠ y}.ncard from by omega) (Nat.dvd_sub hm hd)
    omega
  · have hle := Set.ncard_le_ncard hs
    omega

private theorem common_neighbor {g : G} (h : (toPerm (β := α) g).IsCycle)
    {B : Set α} (hB : IsBlock (zpowers g) B) {x : α} (hx : x ∈ B) (hx' : g • x ≠ x) :
    g ^ (max 1 ({y : α | g • y ≠ y}.ncard / B.ncard)) • x ∈ B := by
  let t := max 1 ({y : α | g • y ≠ y}.ncard / B.ncard)
  have ht : g ^ t • B = B := by
    rcases cycle_block_or h hB hx hx' with he | ⟨_,hs⟩
    · have hpos : 0 < (orbit (zpowers g) B).ncard :=
        (Set.ncard_pos).mpr ⟨B, mem_orbit_self B⟩
      have hdiv : t = (stabilizer (zpowers g) B).index := by
        dsimp only [t]
        rw [← he, Nat.mul_div_cancel_left _ ((Set.ncard_pos).mpr ⟨x,hx⟩),
          index_stabilizer, max_eq_right hpos]
      rw [hdiv]
      exact (stabilizer (zpowers g) B).pow_index_mem ⟨g, mem_zpowers g⟩
    · exact (stabilizer G B).pow_mem hs t
  have hmem : g ^ t • x ∈ g ^ t • B := smul_mem_smul_set hx
  rw [ht] at hmem
  exact hmem

private theorem different_neighbor {g : G} (h : (toPerm (β := α) g).IsCycle)
    {x : α} (hx : g • x ≠ x) {m : ℕ} (hm : 1 < m) :
    g ^ (max 1 ({y : α | g • y ≠ y}.ncard / m)) • x ≠ x := by
  classical
  let := Fintype.ofFinite α
  let σ := (toPermHom G α) g
  have hc : σ.IsCycle := h
  have hs : {y : α | g • y ≠ y} = (σ.support : Set α) := by
    ext y
    simp only [mem_ofPred_eq, Finset.mem_coe, Equiv.Perm.mem_support]
    rfl
  have hc' : σ.IsCycleOn (σ.support : Set α) := by
    rw [← hs]
    exact h.isCycleOn
  have hx' : x ∈ σ.support := Equiv.Perm.mem_support.mpr hx
  rw [hs, Set.ncard_coe_finset]
  let t := max 1 (σ.support.card / m)
  have hlt : t < σ.support.card :=
    max_lt hc.two_le_card_support (Nat.div_lt_self (by have := hc.two_le_card_support; omega) hm)
  intro he
  have he' : (σ ^ t) x = x := by
    dsimp only [σ]
    rw [← map_pow]
    exact he
  exact hlt.not_ge (Nat.le_of_dvd (by dsimp [t]; omega) ((hc'.pow_apply_eq hx').mp he'))

/-- Under double transitivity, two given distinct points cannot share a block
for too many choices of base point. Only the weak bound m is needed. -/
private theorem shared_block_bound (h₂ : IsMultiplyPretransitive G α 2)
    {a x y : α} (hxy : x ≠ y) {B : Set α} (hB : IsBlock (stabilizer G a) B)
    {S : Set α} (hx : x ∉ S)
    (hs : ∀ b ∈ S, ∃ g : G, g • a = b ∧ x ∈ g • B ∧ y ∈ g • B) :
    S.ncard ≤ B.ncard := by
  classical
  let := Fintype.ofFinite α
  let R (z b : α) := ∃ g : G, g • a = b ∧ x ∈ g • B ∧ z ∈ g • B
  let U : Finset α := Finset.univ.erase x
  have hu : ∀ z : α, z ∈ U ↔ z ≠ x := by simp [U]
  refine Nat.le_of_mul_le_mul_left (c := U.card) ?_ (Finset.card_pos.mpr ⟨y,(hu y).mpr hxy.symm⟩)
  apply Finset.card_mul_le_card_mul R
  · intro z hz
    obtain ⟨u, hux, huy⟩ := is_two_pretransitive_iff.mp h₂ hxy ((hu z).mp hz).symm
    rw [← Set.ncard_coe_finset, ← Set.ncard_smul_set u S]
    refine Set.ncard_le_ncard ?_
    rintro _ ⟨b,hb,rfl⟩
    obtain ⟨v,hva,hvx,hvy⟩ := hs b hb
    refine (Finset.mem_bipartiteAbove R).mpr ⟨(hu _).mpr ?_, u * v, ?_, ?_, ?_⟩
    · intro heq
      exact hx ((MulAction.injective u (heq.trans hux.symm)) ▸ hb)
    · rw [mul_smul, hva]
    · rw [mul_smul]
      exact hux ▸ smul_mem_smul_set hvx
    · rw [mul_smul]
      exact huy ▸ smul_mem_smul_set hvy
  · intro b _
    by_cases h : ∃ u : G, u • a = b ∧ x ∈ u • B
    · obtain ⟨u,hua,hux⟩ := h
      rw [← Set.ncard_coe_finset, ← Set.ncard_smul_set u B]
      refine Set.ncard_le_ncard ?_
      intro z hz
      obtain ⟨_, v,hva,hvx,hvz⟩ := (Finset.mem_bipartiteBelow R).mp hz
      have hfix : u⁻¹ * v ∈ stabilizer G a := by
        rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, hva, hua]
      have he : (u⁻¹ * v) • B = B := by
        apply hB.smul_eq_of_nonempty (g := ⟨_,hfix⟩)
        refine ⟨u⁻¹ • x, ?_, (Set.mem_smul_set_iff_inv_smul_mem.mp hux)⟩
        change u⁻¹ • x ∈ (u⁻¹ * v) • B
        rw [mul_smul, Set.smul_mem_smul_set_iff]
        exact hvx
      rw [mul_smul, inv_smul_eq_iff] at he
      exact he ▸ hvz
    · have he : U.bipartiteBelow R b = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨_,v,hva,hvx,_⟩ := (Finset.mem_bipartiteBelow R).mp hz
        exact h ⟨v,hva,hvx⟩
      simp [he]

/-- A double transitive action with a cycle fixing at least two points is
doubly primitive. The proof uses only properties of cyclic orbits. -/
theorem stabilizer_primitive_of_cycle (h₂ : IsMultiplyPretransitive G α 2)
    {g : G} (hc : (toPerm (β := α) g).IsCycle)
    (hf : 2 ≤ {y : α | g • y = y}.ncard) (a : α) :
    IsPreprimitive (stabilizer G a) (ofStabilizer G a) := by
  have htr : IsPretransitive G α := isPretransitive_of_is_two_pretransitive
  have htr' : IsPretransitive (stabilizer G a) (ofStabilizer G a) := by
    rw [← is_one_pretransitive_iff, ← ofStabilizer.isMultiplyPretransitive]
    exact h₂
  refine { toIsPretransitive := htr', isTrivialBlock_of_isBlock := ?_ }
  intro C hC
  by_cases hs : C.Subsingleton
  · exact Or.inl hs
  right
  by_contra hu
  let B : Set α := Subtype.val '' C
  have hB : IsBlock (stabilizer G a) B := isBlock_subtypeVal.mpr hC
  have heq : B.ncard = C.ncard := Set.ncard_image_of_injective C Subtype.val_injective
  have hm : 1 < B.ncard := by
    rw [heq, lt_iff_not_ge, Set.ncard_le_one_iff_subsingleton]
    exact hs
  have hne : C.Nonempty := (Set.ncard_pos).mp (by omega)
  have hd : B.ncard ∣ Nat.card α - 1 := by
    rw [heq, ← nat_card_ofStabilizer_eq G a]
    exact hC.ncard_dvd_card hne
  have hle : 2 * B.ncard ≤ Nat.card α - 1 := by
    rw [heq, mul_comm, ← nat_card_ofStabilizer_eq G a]
    exact le_of_not_gt (fun h ↦ hu (hC.eq_univ_of_card_lt h))
  obtain ⟨c,hc'⟩ := hne
  have hca : (c : α) ≠ a := c.prop
  have hc0 := hc
  obtain ⟨x,hx,_⟩ := hc0
  change g • x ≠ x at hx
  let S := {y : α | g • y = y}
  have hD (b : α) (hb : b ∈ S) :
      ∃ u : G, u • a = b ∧ x ∈ u • B ∧ IsBlock (zpowers g) (u • B) := by
    have hxb : x ≠ b := fun he ↦ hx (he.symm ▸ hb)
    obtain ⟨u,huc,hua⟩ := is_two_pretransitive_iff.mp h₂ hca hxb
    refine ⟨u,hua,⟨c,⟨c,hc',rfl⟩,huc⟩,?_⟩
    have huB : IsBlock (stabilizer G b) (u • B) := by
      rw [← hua, stabilizer_smul_eq_stabilizer_map_conj]
      exact hB.of_subgroup_of_conjugate u
    have hsub : zpowers g ≤ stabilizer G b := zpowers_le.mpr hb
    intro v w h
    exact huB (g₁ := ⟨v,hsub v.prop⟩) (g₂ := ⟨w,hsub w.prop⟩) h
  have hgt : B.ncard < S.ncard := by
    obtain ⟨b,hb⟩ := (show S.Nonempty from (Set.ncard_pos).mp (by dsimp only [S]; omega))
    obtain ⟨u,_,hxB,huB⟩ := hD b hb
    rw [← Set.ncard_smul_set u B] at hd hle ⊢
    exact fixed_count_gt hc huB hxB hx hd hle hf
  apply hgt.not_ge
  apply shared_block_bound (S := S) h₂ (different_neighbor hc hx hm).symm hB (show x ∉ S from hx)
  intro b hb
  obtain ⟨u,hua,hxB,huB⟩ := hD b hb
  refine ⟨u,hua,hxB,?_⟩
  have hmem := common_neighbor hc huB hxB hx
  rw [Set.ncard_smul_set] at hmem
  exact hmem

private theorem double_of_cycle (hG : IsPreprimitive G α)
    {g : G} (hc : (toPerm (β := α) g).IsCycle) {f : ℕ}
    (hf : {y : α | g • y = y}.ncard = f + 1) :
    IsMultiplyPretransitive G α 2 := by
  let S := {y : α | g • y = y}
  have hlt : f + 2 < Nat.card α := by
    have hne : Sᶜ.Nontrivial := by
      obtain ⟨x,hx,_⟩ := hc
      change g • x ≠ x at hx
      exact ⟨g • x, (MulAction.injective g).ne hx, x, hx, hx⟩
    have hcard : 1 < Sᶜ.ncard := (Set.one_lt_ncard).mpr hne
    have hsum := Set.ncard_add_ncard_compl S
    change S.ncard = f + 1 at hf
    omega
  refine hG.is_two_pretransitive hf hlt ⟨?_⟩
  intro x y
  have heq : orbit (zpowers g) (x : α) = Sᶜ := orbit_zpowers_of_isCycleOn hc.isCycleOn x.prop
  have hy : (y : α) ∈ orbit (zpowers g) (x : α) := heq.symm ▸ y.prop
  obtain ⟨z,hz⟩ := hy
  have hg : g ∈ fixingSubgroup G S := (mem_fixingSubgroup_iff G).mpr (fun _ h ↦ h)
  exact ⟨⟨z,zpowers_le.mpr hg z.prop⟩, Subtype.ext hz⟩

omit [Finite α] in
private theorem restrict_cycle {g : G} (hc : (toPerm (β := α) g).IsCycle)
    {a : α} (ha : g • a = a) :
    (toPerm (β := ofStabilizer G a) (⟨g,ha⟩ : stabilizer G a)).IsCycle := by
  obtain ⟨x,hx,h⟩ := hc
  change g • x ≠ x at hx
  let u : stabilizer G a := ⟨g,ha⟩
  let v : ofStabilizer G a := ⟨x, fun he ↦ hx ((show x = a from he).symm ▸ ha)⟩
  refine ⟨v,fun he ↦ hx (congrArg Subtype.val he),?_⟩
  intro y hy
  obtain ⟨i,hi⟩ := h (y := y.val) (fun he ↦ hy (Subtype.ext he))
  change ((toPermHom G α g) ^ i) x = y.val at hi
  rw [← map_zpow] at hi
  refine ⟨i,?_⟩
  change ((toPermHom (stabilizer G a) (ofStabilizer G a) u) ^ i) v = y
  rw [← map_zpow]
  exact Subtype.ext hi

/-- Marggraff's theorem. A primitive action containing a single cycle
with f fixed points is (f+1)-transitive. -/
theorem marggraff (hG : IsPreprimitive G α)
    {g : G} (hc : (toPerm (β := α) g).IsCycle)
    {f : ℕ} (hf : {y : α | g • y = y}.ncard = f) :
    IsMultiplyPretransitive G α (f + 1) := by
  induction f generalizing G α with
  | zero => exact is_one_pretransitive_iff.mpr hG.toIsPretransitive
  | succ f ih =>
    have h₂ := double_of_cycle hG hc hf
    by_cases hzero : f = 0
    · subst f
      exact h₂
    obtain ⟨a,ha⟩ := ((Set.ncard_pos).mp
      (show 0 < {y : α | g • y = y}.ncard from by omega))
    let u : stabilizer G a := ⟨g,ha⟩
    have hprimitive := stabilizer_primitive_of_cycle h₂ hc (by omega) a
    rw [ofStabilizer.isMultiplyPretransitive (a := a)]
    apply ih hprimitive (restrict_cycle hc ha)
    let S := {y : ofStabilizer G a | u • y = y}
    have heq : {y : α | g • y = y} = insert a (Subtype.val '' S) := by
      ext z
      constructor
      · intro hz
        by_cases hza : z = a
        · exact Or.inl hza
        · exact Or.inr ⟨⟨z,hza⟩, Subtype.ext hz, rfl⟩
      · rintro (rfl | ⟨v,hv,rfl⟩)
        · exact ha
        · exact congrArg Subtype.val (show u • v = v from hv)
    rw [heq, Set.ncard_insert_of_notMem (notMem_val_image G S),
      Set.ncard_image_of_injective _ Subtype.val_injective] at hf
    exact Nat.add_right_cancel hf

end TaylorGalois
