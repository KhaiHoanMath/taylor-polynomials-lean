import TaylorGalois.CommutatorSupport
import TaylorGalois.CommutatorAverage
import Mathlib.Tactic.Linarith

/-!
# A one-quarter support criterion for alternating containment

In a doubly transitive group let `σ` have minimal nonempty support `S` of
size `m`. Fix `x ∈ S` and conjugate by a uniformly chosen element of its
stabilizer. If the conjugate sends `x` outside `S`, the commutator is
nontrivial and moves at most three times the intersection size.

A first average handles small `m`. For `m ≥ 9`, if `σ x ≠ σ⁻¹ x`, then a
commuting conjugate has at least three points in the intersection. A second
average thus rules out every such `σ`. Equality in the commutator bound
would give a new minimal element with exactly this forbidden property,
so the bound is strict. A final average excludes `m ≤ n/4` unless `m ≤ 3`.
-/

open Equiv Equiv.Perm Finset MulAction
open scoped Classical
namespace TaylorGalois

variable {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)}
  {σ τ : Perm α} {x : α}

namespace Commutator

theorem card_common_conj (σ g : Perm α) :
    (common σ (g * σ * g⁻¹)).card = (σ.support.filter (fun i => g i ∈ σ.support)).card := by
  symm
  rw [common,support_conj]
  apply card_bij (fun i _ => g i)
  · intro i hi
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨h₂,mem_map.mpr ⟨i,h₁,rfl⟩⟩
  · exact fun _ _ _ _ h => g.injective h
  · intro i hi
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp h₂
    exact ⟨j,mem_filter.mpr ⟨hj,h₁⟩,rfl⟩

private theorem compare (h₂ : IsMultiplyPretransitive G α 2)
    (hσ : σ ∈ G) (hx : x ∈ σ.support) {c b : ℕ}
    (exit : ∀ τ ∈ G, x ∈ common σ τ → τ x ∉ σ.support → c ≤ 3*(common σ τ).card)
    (stay : ∀ τ ∈ G, x ∈ common σ τ → τ x ∈ σ.support → b ≤ 3*(common σ τ).card) :
    c*(Nat.card α-1) + b*(σ.support.card-1) ≤
      3*((Nat.card α-1)+(σ.support.card-1)^2) + c*(σ.support.card-1) := by
  let H := stabilizer G x
  have fix (g : H) : g • x = x := g.property
  have trans (y : α) (hy : y ≠ x) (z : α) (hz : z ≠ x) : ∃ g : H, g • y = z := by
    obtain ⟨g,hg,hg'⟩ := is_two_pretransitive_iff.mp h₂ hy.symm hz.symm
    exact ⟨⟨g,hg⟩,hg'⟩
  have aux (g : H) :
      ∃ τ ∈ G, x ∈ common σ τ ∧ τ x = g • σ x ∧
        (common σ τ).card = (σ.support.filter (fun i => g • i ∈ σ.support)).card := by
    let f : Perm α := g.val.val
    have hf : f x = x := fix g
    have he : (f*σ*f⁻¹) x = g • σ x := by
      have hi : f⁻¹ x = x := f.injective ((f.apply_symm_apply x).trans hf.symm)
      rw [Perm.mul_apply,Perm.mul_apply,hi]
      rfl
    refine ⟨f*σ*f⁻¹,G.mul_mem (G.mul_mem g.val.prop hσ) (G.inv_mem g.val.prop),
      mem_inter.mpr ⟨hx,mem_support.mpr ?_⟩, he, card_common_conj σ f⟩
    rw [he]
    exact fun h => (mem_support.mp hx) (MulAction.injective g (h.trans (fix g).symm))
  apply average fix trans hx (mem_support.mp hx)
  · intro g hg
    obtain ⟨τ,hτ,hx',he,hc⟩ := aux g
    rw [← hc]
    exact exit τ hτ hx' (by rwa [he])
  · intro g hg
    obtain ⟨τ,hτ,hx',he,hc⟩ := aux g
    rw [← hc]
    exact stay τ hτ hx' (by rwa [he])

private theorem two_common (hx : x ∈ common σ τ) (h : τ x ∈ σ.support) :
    6 ≤ 3*(common σ τ).card := by
  have ht := (mem_inter.mp hx).2
  have hn := mem_support.mp ht
  have hv : τ x ∈ common σ τ := mem_inter.mpr ⟨h,mem_support.mpr (τ.injective.ne hn)⟩
  have hs : ({x,τ x} : Finset α) ⊆ common σ τ := by
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨hx,hv⟩
  have hh := card_le_card hs
  rw [card_pair hn.symm] at hh
  omega

private theorem small_case {m n : ℕ} (hn : 40 ≤ n) (hm : 4 ≤ m) (h : m < 9)
    (ha : m*(n-1)+6*(m-1) ≤ 3*((n-1)+(m-1)^2)+m*(m-1)) : False := by
  interval_cases m <;> norm_num at ha <;> omega

private theorem long_case {m n : ℕ} (hm : 9 ≤ m) (h : 4*m ≤ n)
    (ha : m*(n-1)+9*(m-1) ≤ 3*((n-1)+(m-1)^2)+m*(m-1)) : False := by
  cases m with
  | zero => omega
  | succ m =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [Nat.add_sub_cancel] at ha hm h
      nlinarith

private theorem strict_case {m n : ℕ} (hm : 9 ≤ m) (h : 4*m ≤ n)
    (ha : (m+1)*(n-1)+6*(m-1) ≤ 3*((n-1)+(m-1)^2)+(m+1)*(m-1)) : False := by
  cases m with
  | zero => omega
  | succ m =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [Nat.add_sub_cancel] at ha hm h
      nlinarith

private theorem minimal_symmetric (h₂ : IsMultiplyPretransitive G α 2)
    (hσ : σ ∈ G) (hm : 9 ≤ σ.support.card) (hs : 4*σ.support.card ≤ Nat.card α)
    (hmin : ∀ π ∈ G, π ≠ 1 → σ.support.card ≤ π.support.card)
    (x : α) : σ x = σ⁻¹ x := by
  by_contra h
  have hx : x ∈ σ.support := by
    apply mem_support.mpr
    intro e
    apply h
    have e' : σ⁻¹ x = x := σ.injective ((σ.apply_symm_apply x).trans e.symm)
    exact e.trans e'.symm
  apply long_case hm hs
  apply compare h₂ hσ hx
  · intro τ hτ _ hy
    exact (hmin _ (defect_mem hσ hτ) (nontrivial hx hy)).trans (support_le σ τ)
  · intro τ hτ hx' _
    by_cases he : defect σ τ = 1
    · have := commuting_three he hx' h
      omega
    · exact hm.trans ((hmin _ (defect_mem hσ hτ) he).trans (support_le σ τ))

theorem minimal_le_three (h₂ : IsMultiplyPretransitive G α 2) (hn : 40 ≤ Nat.card α)
    (hσ : σ ∈ G) (hs : 4*σ.support.card ≤ Nat.card α)
    (hmin : ∀ π ∈ G, π ≠ 1 → σ.support.card ≤ π.support.card) : σ.support.card ≤ 3 := by
  by_contra! hm
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < σ.support.card by omega)
  by_cases h : σ.support.card < 9
  · apply small_case hn hm h
    exact compare h₂ hσ hx (fun τ hτ _ hy =>
      (hmin _ (defect_mem hσ hτ) (nontrivial hx hy)).trans (support_le σ τ))
      (fun _ _ => two_common)
  have hm9 : 9 ≤ σ.support.card := by omega
  apply strict_case hm9 hs
  apply compare h₂ hσ hx _ (fun _ _ => two_common)
  intro τ hτ hx' hy
  by_contra! hle
  have hg := defect_mem hσ hτ
  have hm' := hmin _ hg (nontrivial hx hy)
  have hu := support_le σ τ
  have he : (defect σ τ).support.card = σ.support.card := by omega
  apply equality_case (by omega) hx' hy
  apply minimal_symmetric h₂ hg
  · rwa [he]
  · rwa [he]
  · rwa [he]

end Commutator

/-- A doubly transitive group of degree at least forty containing a
nonidentity permutation moving at most one quarter of the points
contains the alternating group. -/
theorem alternating_of_small_support (h₂ : IsMultiplyPretransitive G α 2)
    (hn : 40 ≤ Nat.card α) (hσ : σ ∈ G) (hne : σ ≠ 1)
    (hsmall : 4 * σ.support.card ≤ Nat.card α) : alternatingGroup α ≤ G := by
  let P (m : ℕ) := ∃ τ ∈ G, τ ≠ 1 ∧ τ.support.card = m
  have ex : ∃ m, P m := ⟨_,σ,hσ,hne,rfl⟩
  obtain ⟨τ,hτ,ht,he⟩ := Nat.find_spec ex
  have hmin (π : Perm α) (hp : π ∈ G) (h : π ≠ 1) : τ.support.card ≤ π.support.card :=
    he.le.trans (Nat.find_min' ex ⟨π,hp,h,rfl⟩)
  have hs : 4*τ.support.card ≤ Nat.card α :=
    (Nat.mul_le_mul_left 4 (hmin σ hσ hne)).trans hsmall
  have hu := Commutator.minimal_le_three h₂ hn hτ hs hmin
  have hl := two_le_card_support_of_ne_one ht
  apply alternating_of_short_cycle (isPreprimitive_of_is_two_pretransitive h₂) hτ _ (by omega)
  rcases (show τ.support.card = 2 ∨ τ.support.card = 3 by omega) with h|h
  · exact (card_support_eq_two.mp h).isCycle
  · exact (card_support_eq_three_iff.mp h).isCycle

end TaylorGalois
