import TaylorGalois.Permutation

/-!
# Averaging translates through a prescribed point

Let `H` fix `x` and act transitively on its complement. For a finite set
`S` containing `x`, we double-count the incidences between `S` and translates
`g S`. We keep all identities integral.
-/

open Finset MulAction
noncomputable section
namespace TaylorGalois.Commutator

variable {α H : Type*} [Fintype α] [DecidableEq α] [Group H] [Fintype H] [MulAction H α]
    {x : α} {S : Finset α}

private def hit (H : Type*) [Group H] [Fintype H] [MulAction H α] (S : Finset α) (y : α) : ℕ :=
  ∑ g : H, if g • y ∈ S then 1 else 0

private theorem hit_eq (fix : ∀ g : H, g • x = x)
    (trans : ∀ y : α, y ≠ x → ∀ z : α, z ≠ x → ∃ g : H, g • y = z)
    (hx : x ∈ S) (y : α) (hy : y ≠ x) :
    hit H S y * (Nat.card α - 1) = Fintype.card H * (S.card - 1) := by
  let fiber (z : α) := ∑ g : H, if g • y = z then 1 else 0
  have same (z : α) (hz : z ≠ x) : fiber z = fiber y := by
    obtain ⟨t,ht⟩ := trans z hz y hy
    apply Fintype.sum_equiv (Equiv.mulLeft t)
    intro g
    change (if g • y = z then 1 else 0) = if (t*g) • y = y then 1 else 0
    rw [mul_smul]
    have he : t • g • y = y ↔ g • y = z := by
      exact ⟨fun h => MulAction.injective t (h.trans ht.symm), fun h => by rw [h,ht]⟩
    simp only [he]
  have identity (U : Finset α) (hxU : x ∈ U) :
      hit H U y = (U.card-1)*fiber y := by
    calc
      hit H U y = ∑ g : H, ∑ z ∈ U.erase x, if g • y = z then 1 else 0 := by
        apply sum_congr rfl
        intro g _
        have h : g • y ≠ x := fun he => hy (MulAction.injective g (he.trans (fix g).symm))
        simp [h]
      _ = ∑ z ∈ U.erase x, fiber z := by rw [sum_comm]
      _ = ∑ _z ∈ U.erase x, fiber y := sum_congr rfl fun z hz => same z (mem_erase.mp hz).1
      _ = (U.card-1)*fiber y := by rw [sum_const,card_erase_of_mem hxU,smul_eq_mul]
  have h := identity univ (mem_univ x)
  have hu : hit H univ y = Fintype.card H := by simp [hit]
  rw [hu, card_univ,← Nat.card_eq_fintype_card (α := α)] at h
  rw [identity S hx, h]
  ring

private theorem intersection_sum (fix : ∀ g : H, g • x = x)
    (trans : ∀ y : α, y ≠ x → ∀ z : α, z ≠ x → ∃ g : H, g • y = z)
    (hx : x ∈ S) :
    (∑ g : H, (S.filter (fun i => g • i ∈ S)).card) * (Nat.card α-1) =
      Fintype.card H * ((Nat.card α-1)+(S.card-1)^2) := by
  have h : ∑ g : H, (S.filter (fun i => g • i ∈ S)).card = ∑ y ∈ S, hit H S y := by
    unfold hit
    rw [sum_comm]
    simp only [sum_boole,Nat.cast_id]
  have hx' : hit H S x = Fintype.card H := by simp [hit,fix,hx]
  rw [h,← add_sum_erase _ _ hx,hx',add_mul,sum_mul]
  rw [sum_congr rfl fun y hy => hit_eq fix trans hx y (mem_erase.mp hy).1,
    sum_const,card_erase_of_mem hx,smul_eq_mul]
  ring

/-- If the triple intersection count has lower bounds `c` on exits and
`b` on returns of the second point, the weighted average satisfies this
inequality. -/
theorem average (fix : ∀ g : H, g • x = x)
    (trans : ∀ y : α, y ≠ x → ∀ z : α, z ≠ x → ∃ g : H, g • y = z)
    (hx : x ∈ S) {y : α} (hy : y ≠ x) {c b : ℕ}
    (exit : ∀ g : H, g • y ∉ S → c ≤ 3*(S.filter (fun i => g • i ∈ S)).card)
    (stay : ∀ g : H, g • y ∈ S → b ≤ 3*(S.filter (fun i => g • i ∈ S)).card) :
    c*(Nat.card α-1) + b*(S.card-1) ≤
      3*((Nat.card α-1)+(S.card-1)^2) + c*(S.card-1) := by
  let i (g : H) := if g • y ∈ S then 1 else 0
  let I (g : H) := (S.filter (fun j => g • j ∈ S)).card
  have he (g : H) : c+b*i g ≤ 3*I g + c*i g := by
    by_cases h : g • y ∈ S
    · simp only [i,h,if_true,mul_one, I]
      rw [add_comm c]
      exact Nat.add_le_add_right (stay g h) _
    · simpa only [i,I,h,if_false,mul_zero,add_zero] using exit g h
  have hs := sum_le_sum (s := univ) fun g _ => he g
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum,
    ← mul_sum,← mul_sum] at hs
  have hs' := Nat.mul_le_mul_right (Nat.card α-1) hs
  rw [add_mul,add_mul,mul_assoc b,mul_assoc 3,mul_assoc c,intersection_sum fix trans hx,
    show (∑ g, i g) * (Nat.card α-1) = Fintype.card H * (S.card-1) from hit_eq fix trans hx y hy] at hs'
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := H))
  convert hs' using 1 <;> ring

end TaylorGalois.Commutator
