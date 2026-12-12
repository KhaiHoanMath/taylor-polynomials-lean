import TaylorGalois.InertiaTwelveOrbits

/-!
# Agreement on two triples

Write the nine-cycle as translation by one modulo nine. Its cube has
three orbits of size three. A fixed-point-free permutation of order
three commuting with the cube has the same displacement at two of
these orbits. If it preserves the orbits there are only two possible
displacements. If it cycles them, the three displacements add to zero
modulo nine, forcing two to coincide.
-/

open Equiv Equiv.Perm Finset
open scoped Classical

namespace TaylorGalois.Inertia.Twelve.Nine

variable {α : Type*} [Fintype α] [DecidableEq α] {P : Subgroup (Perm α)}
  {σ τ : Perm α} {U : Finset α} {x y : α} {k : ℕ}

private theorem repeat_displacement (i j k : ℕ) (hi : i < 9) (hj : j < 9) (hk : k < 9)
    (hi' : ¬3 ∣ i) (hj' : ¬3 ∣ j) (hk' : ¬3 ∣ k)
    (he : 9 ∣ k+j+i) : i = j ∨ i = k ∨ j = k := by
  have h : ∀ a b c : Fin 9, (¬ 3 ∣ a.val) → (¬ 3 ∣ b.val) → (¬ 3 ∣ c.val) →
      9 ∣ c.val + b.val + a.val → a.val = b.val ∨ a.val = c.val ∨ b.val = c.val := by
    decide +kernel
  exact h ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ hi' hj' hk' he

omit [Fintype α] [DecidableEq α] in
private theorem map_same (h : Commute (σ^3) τ) (he : (σ^3).SameCycle x y) :
    (σ^3).SameCycle (τ x) (τ y) := by
  obtain ⟨i,rfl⟩ := he
  exact ⟨i,by rw [← Perm.mul_apply,(h.zpow_left i).eq,Perm.mul_apply]⟩

omit [Fintype α] [DecidableEq α] in
private theorem matching {z : α} {i j k : ℕ} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (hxy : ¬ (σ^3).SameCycle x y) (hxz : ¬ (σ^3).SameCycle x z)
    (hyz : ¬ (σ^3).SameCycle y z)
    (hi : (σ^i) x = τ x) (hj : (σ^j) y = τ y) (hk : (σ^k) z = τ z)
    (he : i = j ∨ i = k ∨ j = k) :
    ∃ x ∈ U, ∃ y ∈ U, ¬ (σ^3).SameCycle x y ∧
      ∃ k : ℕ, (σ^k) x = τ x ∧ (σ^k) y = τ y := by
  rcases he with rfl | rfl | rfl
  · exact ⟨x,hx,y,hy,hxy,i,hi,hj⟩
  · exact ⟨x,hx,z,hz,hxz,i,hi,hk⟩
  exact ⟨y,hy,z,hz,hyz,j,hj,hk⟩

variable (h : Nine σ U)
include h

theorem same_iff (hx : x ∈ U) (he : (σ^k) x = y) :
    (σ^3).SameCycle x y ↔ 3 ∣ k := by
  constructor
  · intro hs
    obtain ⟨j,_,_,hj⟩ := SameCycle.exists_pow_eq (σ^3) hs
    rw [← pow_mul] at hj
    have := h.power_congr hx (he.trans hj.symm)
    omega
  · rintro ⟨m,rfl⟩
    exact ⟨(m:ℤ),by rw [zpow_natCast,← pow_mul,he]⟩

theorem match_offset (hτ : ∀ x, τ x ∈ U ↔ x ∈ U) (h₃ : τ^3 = 1)
    (hf : ∀ x, τ x ≠ x) (hc : Commute (σ^3) τ) :
    ∃ x ∈ U, ∃ y ∈ U, ¬ (σ^3).SameCycle x y ∧
      ∃ k : ℕ, (σ^k) x = τ x ∧ (σ^k) y = τ y := by
  by_cases hpres : ∀ x ∈ U, (σ^3).SameCycle x (τ x)
  · obtain ⟨x,hx⟩ := h.nonempty
    let y := σ x
    let z := σ y
    have e₁ : (σ^1) x = y := by rw [pow_one]
    have e₂ : (σ^1) y = z := by rw [pow_one]
    have e₃ : (σ^2) x = z := by rw [pow_two,Perm.mul_apply]
    have hy : y ∈ U := e₁ ▸ (h.mem_iff x 1).mpr hx
    have hz : z ∈ U := e₂ ▸ (h.mem_iff y 1).mpr hy
    have aux (w : α) (hw : w ∈ U) : ∃ i : ℕ, (σ^i) w = τ w ∧ (i = 3 ∨ i = 6) := by
      obtain ⟨i,hi,he⟩ := h.pos_offset hw ((hτ w).mpr hw)
      have := (h.same_iff hw he).mp (hpres _ hw)
      have hne : i ≠ 0 := by
        intro h0
        rw [h0,pow_zero] at he
        exact hf _ he.symm
      exact ⟨i,he,by omega⟩
    obtain ⟨i,hi,ei⟩ := aux x hx
    obtain ⟨j,hj,ej⟩ := aux y hy
    obtain ⟨k,hk,ek⟩ := aux z hz
    exact matching hx hy hz ((h.same_iff hx e₁).not.mpr (by decide))
      ((h.same_iff hx e₃).not.mpr (by decide)) ((h.same_iff hy e₂).not.mpr (by decide))
      hi hj hk (by omega)
  push Not at hpres
  obtain ⟨x,hx,hxy⟩ := hpres
  let y := τ x
  let z := τ y
  have hy : y ∈ U := (hτ _).mpr hx
  have hz : z ∈ U := (hτ _).mpr hy
  have he : τ z = x := by
    change τ (τ (τ x)) = x
    rw [← Perm.mul_apply,← Perm.mul_apply,← pow_two,← pow_succ,h₃]
    rfl
  have hxz : ¬ (σ^3).SameCycle x z := by
    intro hs
    have hh := map_same hc hs.symm
    rw [he] at hh
    exact hxy hh
  have hyz : ¬ (σ^3).SameCycle y z := by
    intro hs
    have hh := map_same hc hs.symm
    rw [he] at hh
    exact hxz hh
  obtain ⟨i,hi,ei⟩ := h.pos_offset hx hy
  obtain ⟨j,hj,ej⟩ := h.pos_offset hy hz
  obtain ⟨k,hk,ek⟩ := h.pos_offset hz hx
  have hd : 9 ∣ k+j+i := (h.period _ hx _).mp (by
    rw [pow_add,pow_add,Perm.mul_apply,Perm.mul_apply,ei,ej,ek])
  have ek' : (σ^k) z = τ z := ek.trans he.symm
  exact matching hx hy hz hxy hxz hyz ei ej ek' (repeat_displacement i j k hi hj hk
    ((h.same_iff hx ei).not.mp hxy) ((h.same_iff hy ej).not.mp hyz)
    ((h.same_iff hz ek).not.mp (fun e => hxz e.symm)) hd)

theorem cube_card (hx : x ∈ U) : ((σ^3).cycleOf x).support.card = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact Short.prime_support_size (by rw [← pow_mul];exact h.pow) (by rw [h.supp];exact hx)

omit h in
theorem cube_distinct (hd : ¬ (σ^3).SameCycle x y) :
    Disjoint ((σ^3).cycleOf x).support ((σ^3).cycleOf y).support := by
  apply disjoint_left.mpr
  intro z hz hz'
  exact hd ((mem_support_cycleOf_iff.mp hz).1.trans (mem_support_cycleOf_iff.mp hz').1.symm)

private theorem not_power (hn : Nat.card α = 12) (h₃ : τ^3 = 1) (hf : ∀ x, τ x ≠ x)
    (k : ℕ) : σ^k ≠ τ := by
  intro he
  rw [← he,← pow_mul,← orderOf_dvd_iff_pow_eq_one,h.order] at h₃
  obtain ⟨m,rfl⟩ : 3 ∣ k := by omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Uᶜ.card by
    rw [card_compl,← Nat.card_eq_fintype_card,hn,h.card];decide)
  have hx' : (σ^3) x = x := notMem_support.mp (by rw [h.supp];exact mem_compl.mp hx)
  exact hf x (by rw [← he,pow_mul,pow_apply_eq_self_of_apply_eq_self hx'])

theorem six_fixed (hn : Nat.card α = 12) (hp : IsPGroup 3 P)
    (hσ : σ ∈ P) (hτ : τ ∈ P) (h₃ : τ^3 = 1) (hf : ∀ x, τ x ≠ x)
    (hmin : ∀ z ∈ P, z ≠ 1 → 6 ≤ z.support.card) :
    ∃ v ∈ P, v.support.card = 6 ∧ Uᶜ ⊆ v.support := by
  have hc := h.central_cube hn hp hσ hτ hmin
  obtain ⟨x,hx,y,hy,hxy,k,ex,ey⟩ := h.match_offset (h.stable hn hp hσ hτ) h₃ hf hc
  let v := (σ^k)⁻¹ * τ
  have hv : v ∈ P := P.mul_mem (P.inv_mem (P.pow_mem hσ k)) hτ
  have hne : v ≠ 1 := mt inv_mul_eq_one.mp (h.not_power hn h₃ hf k)
  let S := ((σ^3).cycleOf x).support ∪ ((σ^3).cycleOf y).support
  have hs : S.card = 6 := by
    unfold S
    rw [card_union_of_disjoint (cube_distinct hxy),h.cube_card hx,h.cube_card hy]
  have hsub : S ⊆ U := by
    rw [← h.supp]
    exact union_subset (support_cycleOf_le _ _) (support_cycleOf_le _ _)
  have hd (a : α) (he : (σ^k) a = τ a) (z : α) (hz : z ∈ ((σ^3).cycleOf a).support) :
      v z = z := by
    obtain ⟨i,rfl⟩ := (mem_support_cycleOf_iff.mp hz).1
    have hv' : Commute (σ^3) v := h.central_cube hn hp hσ hv hmin
    rw [← Perm.mul_apply, ← (hv'.zpow_left i).eq, Perm.mul_apply]
    congr 1
    unfold v
    rw [Perm.mul_apply,← he]
    exact (σ^k).symm_apply_apply _
  have he : v.support = Sᶜ := by
    apply eq_of_subset_of_card_le
    · intro z hz
      apply mem_compl.mpr
      intro hz'
      exact mem_support.mp hz ((mem_union.mp hz').elim (hd x ex z) (hd y ey z))
    rw [card_compl,← Nat.card_eq_fintype_card,hn,hs]
    exact hmin _ hv hne
  exact ⟨v,hv,by rw [he,card_compl,← Nat.card_eq_fintype_card,hn,hs],
    by rw [he];exact compl_le_compl hsub⟩

end TaylorGalois.Inertia.Twelve.Nine
